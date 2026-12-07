import G1.FourthRowBudget

/-! Paper §6.5, Lemma `lem:212budget`: in head 212, a failure has `X₃ ≤ X₂ - 1`.
Only the bounds `Δ_{0,y} ≤ max_c B_c(0,y)` are used; no slack is assumed to vanish. -/

namespace Erdos168G1
open Strip Budgets

/-- `max_c B_c(0,2) ≤ 2q+2+[s=2]` (paper table in Lemma `lem:212budget`). -/
theorem head212_B02_bound {n eps : ℕ}
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (h3 : drop n 3=1+eps) (heps : eps≤1) (c : ℕ) (hc : c<3) :
    rowDelta n 2 c≤2*((rowLength n 2/3 : ℕ) : ℤ)+2+(if rowLength n 2%3=2 then 1 else 0) := by
  obtain ⟨hl0,hl1,_⟩ := head212_lengths h0 h1 h2
  obtain ⟨_,hd⟩ := head212_row_deltas h0 h1 h2 h3 heps c hc
  rw [hd,rowColourCount_formula n 0 c hc,rowColourCount_formula n 1 c hc,hl0,hl1]
  generalize rowLength n 2=t
  obtain rfl | rfl | rfl : c=0 ∨ c=1 ∨ c=2 := by omega
  all_goals norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.reduceAdd,Nat.sub_zero]
  all_goals push_cast
  all_goals split_ifs <;> omega

/-- `max_c (θ₃(c)+γ) ≤ q+[s=2]`, the fourth-row part of `max_c B_c(0,4)`. -/
theorem head212_B04_bound {n eps : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (h3 : drop n 3=1+eps) (heps : eps≤1) (c : ℕ) (hc : c<3) :
    (rowColourCount n 3 c : ℤ)+gamma (n/81) ((c+1)%3)≤
      ((rowLength n 2/3 : ℕ) : ℤ)+(if rowLength n 2%3=2 then 1 else 0) := by
  obtain ⟨_,_,hl3⟩ := head212_lengths h0 h1 h2
  rw [head212_fourth_gamma hn h0 h1 h2 h3 heps c hc,rowColourCount_formula n 3 c hc]
  have hr : rowLength n 3=rowLength n 2-2 := by omega
  have hp : 4≤rowLength n 2 := by
    have hh := (board_rows n 3 2).mp (mem_board.mpr (by norm_num [weight]; omega))
    omega
  rw [hr]
  generalize rowLength n 2=t at hp ⊢
  obtain rfl | rfl | rfl : c=0 ∨ c=1 ∨ c=2 := by omega
  all_goals norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.reduceAdd,Nat.sub_zero]
  all_goals push_cast
  all_goals split_ifs <;> omega

theorem head212_budget {n eps : ℕ} {Y : Finset Point}
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (h3 : drop n 3=1+eps) (heps : eps≤1)
    (hn : 6912≤n)
    (hb : HB (rowLength n 2) (selectedRow Y 0) (selectedRow Y 1) (selectedRow Y 2)
      (max3 (rowDelta n 1 0-slack n 0) (rowDelta n 1 1-slack n 1) (rowDelta n 1 2-slack n 2))
      (max3 (rowDelta n 2 0-slack n 0) (rowDelta n 2 1-slack n 1) (rowDelta n 2 2-slack n 2)))
    (h4 : (selectedRow Y 3 : ℤ)≤
      max3 ((rowColourCount n 3 0 : ℤ)+gamma (n/81) 1-slack n 0)
        ((rowColourCount n 3 1 : ℤ)+gamma (n/81) 2-slack n 1)
        ((rowColourCount n 3 2 : ℤ)+gamma (n/81) 0-slack n 2)-1) :
    selectedRow Y 3+1≤selectedRow Y 2 := by
  have a0 := head212_B02_bound h0 h1 h2 h3 heps 0 (by decide)
  have a1 := head212_B02_bound h0 h1 h2 h3 heps 1 (by decide)
  have a2 := head212_B02_bound h0 h1 h2 h3 heps 2 (by decide)
  have b0 := head212_B04_bound hn h0 h1 h2 h3 heps 0 (by decide)
  have b1 := head212_B04_bound hn h0 h1 h2 h3 heps 1 (by decide)
  have b2 := head212_B04_bound hn h0 h1 h2 h3 heps 2 (by decide)
  norm_num only [Nat.reduceAdd,Nat.reduceMod] at b0 b1 b2
  have s0 : (0:ℤ)≤slack n 0 := by positivity
  have s1 : (0:ℤ)≤slack n 1 := by positivity
  have s2 : (0:ℤ)≤slack n 2 := by positivity
  unfold HB at hb
  have ht : rowLength n 2=3*(rowLength n 2/3)+rowLength n 2%3 := by omega
  unfold max3 at hb h4
  split_ifs at a0 a1 a2 b0 b1 b2 <;> omega

#print axioms head212_budget
end Erdos168G1
