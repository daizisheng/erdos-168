import G1.StripPopulation
import G1.ColumnBudgets
import G1.PartialBlockGrammar

namespace Erdos168G1.Strip

theorem last_asLetter (a : Mask) (bs : List Mask) (l : Words.Letter) :
    Words.last l ((a::bs).map asLetter)=(if l=asLetter (lastFrom a bs) then 1 else 0) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => exact ih b

theorem cap_column_zero (c : CapMask) (hc : capCost c=0) (i : Fin 3) : capColumn c i=0 := by
  have ht : ∀ c : CapMask, capCost c=0 → ∀ i : Fin 3, capColumn c i=0 := by decide
  exact ht c hc i

theorem normalized_vertical {D Y : Finset Point} (hY : IsCover D Y)
    (k : ℕ) (hk : 0<k) (kind : CapKind) (hkind : kind=.B ∨ kind=.C)
    (hshape : HasStripShape D k kind) (heq : (Y.filter (fun p => p.1<3)).card=k) :
    let w := (readRows Y 0 k).map asLetter
    Words.Valid w ∧ w.length=k ∧ Words.last .R w=0 ∧
      ∀ i : Fin 3, Words.count (colLetter i) w=selectedColumn Y i.val := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have hoff : capOffset kind=0 := by rcases hkind with rfl | rfl <;> rfl
  have heq' : (Y.filter (fun p => p.1<3)).card=m+1+capOffset kind := by omega
  obtain ⟨hf,hz,hc⟩ := actual_capped_strip_equality hY m kind hshape heq'
  have hs := initial_zero_small _ hf
  have ht := small_last _ _ hs hz
  simp only [last_readRows,Nat.zero_add] at ht
  have hlc := cap_legal_read hY (m+1) (by omega) kind (shape_cap hshape)
    (fun i hi => shape_full hshape i m hi (by omega))
  simp only [Nat.add_sub_cancel] at hlc
  have hend : asLetter (readMask Y m)≠Words.Letter.R := by
    rcases hkind with rfl | rfl
    · have hh := normalized_cap_B _ _ ht hlc (by simpa only [capOffset,Nat.zero_add] using hc)
      rcases hh with hh | hh <;> rw [hh] <;> decide
    · have hh := normalized_cap_C _ _ ht hlc (by simpa only [capOffset,Nat.zero_add] using hc)
      rw [hh]; decide
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [readRows,Nat.zero_add] using normalized_valid _ _ hs hz
  · rw [List.length_map,readRows_length]
  · simp only [readRows,Nat.zero_add,last_asLetter,last_readRows]
    exact if_neg (Ne.symm hend)
  · intro i
    have he := normalized_actual_columns hY m kind hshape heq' i
    have hcost := repair_cap_cost kind (readMask Y m) (readCap Y (m+1)) ht hlc hc
    rw [hoff] at hcost
    rw [cap_column_zero _ hcost i] at he
    unfold selectedColumn
    simpa only [Nat.cast_zero,Int.add_zero,Nat.cast_inj,Nat.succ_eq_add_one] using he

theorem normalized_vertical_balance {D Y : Finset Point} (hY : IsCover D Y)
    (k : ℕ) (hk : 0<k) (kind : CapKind) (hkind : kind=.B ∨ kind=.C)
    (hshape : HasStripShape D k kind) (heq : (Y.filter (fun p => p.1<3)).card=k) :
    selectedColumn Y 2≤selectedColumn Y 0 ∧
      selectedColumn Y 0+selectedColumn Y 1+selectedColumn Y 2=k := by
  obtain ⟨hv,hlen,hr,hcount⟩ := normalized_vertical hY k hk kind hkind hshape heq
  have hL := hcount ⟨0,by decide⟩
  have hM := hcount ⟨1,by decide⟩
  have hR := hcount ⟨2,by decide⟩
  simp only [colLetter] at hL hM hR
  norm_num at hL hM hR
  have hi := Words.lr_identity _ hv
  have ht := Words.total_count ((readRows Y 0 k).map asLetter)
  omega

theorem original_vertical_singletons {D Y : Finset Point} (hY : IsCover D Y)
    (k : ℕ) (hk : 0<k) (kind : CapKind) (hkind : kind=.B ∨ kind=.C)
    (hshape : HasStripShape D k kind) (heq : (Y.filter (fun p => p.1<3)).card=k)
    (hbalance : selectedColumn Y 0=selectedColumn Y 2) :
    ∀ a∈readRows Y 0 k, Singleton a := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have hoff : capOffset kind=0 := by rcases hkind with rfl | rfl <;> rfl
  have heq' : (Y.filter (fun p => p.1<3)).card=m+1+capOffset kind := by omega
  obtain ⟨hf,hz,hc⟩ := actual_capped_strip_equality hY m kind hshape heq'
  obtain ⟨hv,hlen,hr,hcount⟩ := normalized_vertical hY (m+1) (by omega) kind hkind hshape heq
  have hL := hcount ⟨0,by decide⟩
  have hR := hcount ⟨2,by decide⟩
  norm_num [colLetter] at hL hR
  have hh : Words.count .L ((readRows Y 0 (m+1)).map asLetter)+
      Words.last .R ((readRows Y 0 (m+1)).map asLetter)=
      Words.count .R ((readRows Y 0 (m+1)).map asLetter) := by omega
  simp only [readRows,Nat.zero_add] at hh ⊢
  exact original_singletons_of_balance _ _ hf hz hh

#print axioms original_vertical_singletons
end Erdos168G1.Strip
