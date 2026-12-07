import G1.ActualStripBound
import G1.NormalizedCap

namespace Erdos168G1.Strip
open scoped BigOperators

def colLetter (i : Fin 3) : Words.Letter := if i.val=0 then .L else if i.val=1 then .M else .R

theorem count_normalized (w : List Mask) (h : ∀ a∈w, Small a) (i : Fin 3) :
    (Words.count (colLetter i) (w.map asLetter) : ℤ)=columnSum (w.map normalizeMask) i := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have he : ∀ a : Mask, Small a → ∀ i : Fin 3,
        (if colLetter i=asLetter a then (1 : ℤ) else 0)=bitValue (normalizeMask a) i := by decide
    simp only [List.map_cons,Words.count,columnSum,List.map_map,List.sum_cons,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at *
    rw [he a ha i,ht]

theorem all_small (a : Mask) (bs : List Mask) (ha : Small a) (h : ZeroFrom a bs) :
    ∀ b∈a::bs, Small b := by
  induction bs generalizing a with
  | nil => simpa only [List.mem_singleton,forall_eq] using ha
  | cons b bs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact ih b (zero_step_small a b ha h.1) h.2 x hx

theorem columnSum_readRows (Y : Finset Point) (b n : ℕ) (i : Fin 3) :
    columnSum (readRows Y b n) i =
      ∑ j∈Finset.range n, (if (i.val,b+j)∈Y then (1 : ℤ) else 0) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [readRows,columnSum,List.map_cons,List.sum_cons]
    change bitValue (readMask Y b) i+columnSum (readRows Y (b+1) n) i=_
    rw [ih,Finset.sum_range_succ']
    simp only [bitValue,readMask_bit,decide_eq_true_eq,Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have he : b+1+j=b+(j+1) := by omega
    rw [he]

theorem full_column_card (Y : Finset Point) (n : ℕ) (i : Fin 3) :
    columnSum (readRows Y 0 n) i=(Y.filter (fun p => p.1=i.val ∧ p.2<n)).card := by
  rw [columnSum_readRows]
  simp only [Nat.zero_add]
  have hc : ((Finset.range n).filter (fun b => (i.val,b)∈Y)).card=
      (Y.filter (fun p => p.1=i.val ∧ p.2<n)).card := by
    apply Finset.card_bij (fun b _ => (i.val,b))
    · intro b hb
      obtain ⟨hb,hy⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hy,rfl,Finset.mem_range.mp hb⟩
    · intro b hb c hc he; exact congrArg Prod.snd he
    · intro p hp
      obtain ⟨hy,hx,ht⟩ := Finset.mem_filter.mp hp
      have he : (i.val,p.2)=p := Prod.ext hx.symm rfl
      exact ⟨p.2,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,by simpa only [he] using hy⟩,he⟩
  rw [← hc]
  simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem cap_column_card (Y : Finset Point) (n : ℕ) (h : TailExhausted Y n) (i : Fin 3) :
    capColumn (readCap Y n) i=(Y.filter (fun p => p.1=i.val ∧ n≤p.2)).card := by
  have he : ∀ s : ColumnMask 5, ∀ i : Fin 3,
      capColumn ⟨encodeMask s,encodeMask_lt s⟩ i =
      (Finset.univ.filter (fun j : Fin 5 => (capPos 0 j.val).1=i.val ∧ s j=true)).card := by decide +kernel
  rw [show capColumn (readCap Y n) i=_ from he (fun j => decide (capPos n j.val∈Y)) i]
  apply Finset.card_bij (fun j _ => capPos n j.val)
  · intro j hj
    obtain ⟨_,hx,hy⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨of_decide_eq_true hy,?_,?_⟩
    · fin_cases j <;> simpa [capPos] using hx
    · fin_cases j <;> simp [capPos]
  · intro j hj k hk heq; exact capPos_injective n heq
  · intro p hp
    obtain ⟨hy,hx,ht⟩ := Finset.mem_filter.mp hp
    obtain ⟨j,hj⟩ := h p hy (by omega) ht
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,hj⟩
    · have hh := congrArg Prod.fst hj
      fin_cases j <;> simp only [capPos] at hh ⊢ <;> omega
    · simpa only [hj,decide_eq_true_eq] using hy

theorem actual_column_sum (Y : Finset Point) (n : ℕ) (h : TailExhausted Y n) (i : Fin 3) :
    columnSum (readRows Y 0 n) i+capColumn (readCap Y n) i=(Y.filter (fun p => p.1=i.val)).card := by
  rw [full_column_card,cap_column_card Y n h]
  have hs := Finset.card_filter_add_card_filter_not (s:=Y.filter (fun p => p.1=i.val)) (fun p => p.2<n)
  simp only [Finset.filter_filter,not_lt] at hs
  omega

theorem normalized_actual_columns {D Y : Finset Point} (hY : IsCover D Y)
    (m : ℕ) (kind : CapKind) (hshape : HasStripShape D (m+1) kind)
    (heq : (Y.filter (fun p => p.1<3)).card=m+1+capOffset kind) (i : Fin 3) :
    (Words.count (colLetter i) ((readRows Y 0 (m+1)).map asLetter) : ℤ)+
      capColumn (repairCap (readMask Y m) (readCap Y (m+1))) i = (Y.filter (fun p => p.1=i.val)).card := by
  obtain ⟨hf,hz,he⟩ := actual_capped_strip_equality hY m kind hshape heq
  have hc := cap_legal_read hY (m+1) (by omega) kind (shape_cap hshape)
    (fun i hi => shape_full hshape i m hi (by omega))
  simp only [Nat.add_sub_cancel] at hc
  have hh := normalization_with_cap_columns (readMask Y 0) (readRows Y 1 m) kind
    (readCap Y (m+1)) hf hz (by simpa only [last_readRows,Nat.zero_add] using hc)
    (by simpa only [last_readRows,Nat.zero_add] using he) i
  have ha := actual_column_sum Y (m+1) (shape_tail hY.1 hshape) i
  have hs := all_small _ _ (initial_zero_small _ hf) hz
  have hcount := count_normalized (readMask Y 0::readRows Y 1 m) hs i
  simp only [last_readRows,Nat.zero_add] at hh
  simp only [readRows,Nat.zero_add] at ha ⊢
  omega

#print axioms normalized_actual_columns
end Erdos168G1.Strip
