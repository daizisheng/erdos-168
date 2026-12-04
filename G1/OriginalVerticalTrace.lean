import G1.VerticalBudgetApplication
import G1.VerticalLanguage

namespace Erdos168G1
open Strip Words

theorem vertical_forms_from_actual {n k : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y) (hcost : Y.card+1=g n)
    (hk : 0<k) (kind : CapKind) (hkind : kind=.B ∨ kind=.C)
    (hshape : HasStripShape (board n) k kind) (heq : (Y.filter (fun p => p.1<3)).card=k)
    (hg1 : G1At (n/2)) (hg2 : G1At (n/4)) :
    slack n 0=0 ∧ VerticalForms ((readRows Y 0 k).map asLetter) ∧
      ∀ a∈readRows Y 0 k, Singleton a := by
  obtain ⟨hzero,hbal,hs⟩ := vertical_budget_survivors hn hY hcost hk kind hkind hshape heq hg1 hg2
  have hsingle := original_vertical_singletons hY k hk kind hkind hshape heq hbal
  obtain ⟨hv,hlen,hr,hcount⟩ := normalized_vertical hY k hk kind hkind hshape heq
  have hL := hcount ⟨0,by decide⟩
  have hM := hcount ⟨1,by decide⟩
  have hR := hcount ⟨2,by decide⟩
  norm_num [colLetter] at hL hM hR
  refine ⟨hzero,?_,hsingle⟩
  rcases hkind with hkind | hkind
  · have hm : count .M ((readRows Y 0 k).map asLetter)=count .L ((readRows Y 0 k).map asLetter) := by
      rcases hs with hs | hs
      · omega
      · rw [hkind] at hs
        cases hs.1
    rcases vertical_B_word _ hv hr (by omega) hm with hh | hh
    · exact Or.inl hh
    · exact Or.inr (Or.inr hh)
  · subst kind
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    obtain ⟨hf,hz,hcap⟩ := actual_capped_strip_equality hY m .C hshape (by simpa [capOffset] using heq)
    have hsmall := small_last _ _ (initial_zero_small _ hf) hz
    have hc := cap_legal_read hY (m+1) (by omega) .C (shape_cap hshape)
      (fun i hi => shape_full hshape i m hi (by omega))
    simp only [last_readRows,Nat.zero_add] at hsmall
    simp only [Nat.add_sub_cancel] at hc
    have hm := normalized_cap_C _ _ hsmall hc (by simpa [capOffset] using hcap)
    simp only [Nat.succ_eq_add_one] at hL hM hR hs hv hr
    have hl : last .L ((readRows Y 0 (m+1)).map asLetter)=0 := by
      simp only [readRows,Nat.zero_add,last_asLetter,last_readRows,hm]
      decide
    have hml : count .M ((readRows Y 0 (m+1)).map asLetter)=count .L ((readRows Y 0 (m+1)).map asLetter) ∨
        count .M ((readRows Y 0 (m+1)).map asLetter)=count .L ((readRows Y 0 (m+1)).map asLetter)+1 := by
      rcases hs with hs | hs <;> omega
    rcases vertical_C_word _ hv hl hr (by omega) hml with hh | hh
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)

theorem singleton_L_bit (a : Mask) (ha : Singleton a) :
    bit a 0=true ↔ asLetter a=Words.Letter.L := by
  have ht : ∀ a : Mask, Singleton a → (bit a 0=true ↔ asLetter a=Words.Letter.L) := by decide
  exact ht a ha

theorem raw_vertical_trace {Y : Finset Point} {k : ℕ} (hk : 4≤k)
    (hforms : VerticalForms ((readRows Y 0 k).map asLetter))
    (hsmall : ∀ a∈readRows Y 0 k, Singleton a) :
    (0,0)∉Y ∧ (((0,1)∈Y ∧ (0,2)∉Y) ∨ ((0,1)∉Y ∧ (0,2)∈Y)) ∧ (0,3)∉Y := by
  have hlen : 4≤((readRows Y 0 k).map asLetter).length := by rw [List.length_map,readRows_length]; exact hk
  obtain ⟨ht,h3⟩ := vertical_forms_trace _ hforms hlen
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hk
  have he : k=m+4 := by omega
  rw [he] at ht h3 hsmall
  simp only [readRows,Nat.zero_add,Nat.reduceAdd,List.map_cons,List.take_succ_cons,List.take_zero,
    List.cons.injEq,List.getElem?_cons_succ,List.getElem?_cons_zero] at ht h3
  have hs0 : Singleton (readMask Y 0) := hsmall _ (by simp [readRows])
  have hs1 : Singleton (readMask Y 1) := hsmall _ (by simp [readRows])
  have hs2 : Singleton (readMask Y 2) := hsmall _ (by simp [readRows])
  have hs3 : Singleton (readMask Y 3) := hsmall _ (by simp [readRows])
  have hbit (b : ℕ) (hs : Singleton (readMask Y b)) : (0,b)∈Y ↔ asLetter (readMask Y b)=.L := by
    have hh := singleton_L_bit (readMask Y b) hs
    rw [readMask_bit Y b ⟨0,by decide⟩] at hh
    simpa only [decide_eq_true_eq] using hh
  rw [hbit 0 hs0,hbit 1 hs1,hbit 2 hs2,hbit 3 hs3]
  rcases ht with ht | ht <;> simp_all

/-- SAME original-cover trace; no choice of a different optimum is made. -/
theorem first_failure_vertical_trace {n : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y) (hfail : Y.card<g n)
    (hg1 : G1At (n/2)) (hg2 : G1At (n/4)) (hg3 : G1At (n/8)) :
    slack n 0=0 ∧ (0,0)∉Y ∧
      (((0,1)∈Y ∧ (0,2)∉Y) ∨ ((0,1)∉Y ∧ (0,2)∈Y)) ∧ (0,3)∉Y := by
  obtain ⟨k,hk,h0,h2,hsh,hcost,hrest,heq,hinc⟩ := vertical_failure hn hY hfail hg3
  have hk4 : 4≤k := by
    have hp := (col_mem_iff n 2 3).mp (mem_board.mpr (by norm_num [weight]; omega))
    omega
  rcases hsh with hsh | hsh
  · obtain ⟨hzero,hforms,hsingle⟩ := vertical_forms_from_actual hn hY hcost hk .B (Or.inl rfl) hsh heq hg1 hg2
    exact ⟨hzero,raw_vertical_trace hk4 hforms hsingle⟩
  · obtain ⟨hzero,hforms,hsingle⟩ := vertical_forms_from_actual hn hY hcost hk .C (Or.inr rfl) hsh heq hg1 hg2
    exact ⟨hzero,raw_vertical_trace hk4 hforms hsingle⟩

#print axioms first_failure_vertical_trace
end Erdos168G1
