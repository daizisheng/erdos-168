import G1.DiagonalCounts
import G1.VerticalBudgetApplication

namespace Erdos168G1
open Strip

theorem failure_first_column_population {n : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y) (hfail : Y.card<g n)
    (hg2 : G1At (n/2)) (hg4 : G1At (n/4)) (hg8 : G1At (n/8)) :
    ∃ k, colSize n 0=k+1 ∧ k%3≤1 ∧ selectedColumn Y 0=k/3 := by
  obtain ⟨k,hk,h0,_,hsh,hcost,_,heq,_⟩ := vertical_failure hn hY hfail hg8
  refine ⟨k,h0,?_⟩
  rcases hsh with hsh | hsh
  · obtain ⟨_,_,hs⟩ := vertical_budget_survivors hn hY hcost hk .B (Or.inl rfl) hsh heq hg2 hg4
    rcases hs with hs | hs
    · exact ⟨by omega,hs.2.1⟩
    · cases hs.1
  · obtain ⟨_,_,hs⟩ := vertical_budget_survivors hn hY hcost hk .C (Or.inr rfl) hsh heq hg2 hg4
    rcases hs with hs | hs <;> omega

theorem head122_diagonal_minimum {n q k : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hcost : Y.card+1=g n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (hs0 : slack n 0=0) (horigin : (0,0)∉Y)
    (hl : rowLength n 2=3*q+1) (hrow : selectedRow Y 0=q+1)
    (hk : colSize n 0=k+1) (hmod : k%3≤1) (hcol : selectedColumn Y 0=k/3) :
    g n=g (n/6)+k/3+q+2 ∧ (restrictedCover n Y 1 1).card=g (n/6) := by
  obtain ⟨hl0,_,_⟩ := head122_lengths h0 h1 h2
  have he0 := diagonal_candidate_split (by omega : 1≤n) (by decide : 0<3)
    (head122_diagonal_gamma hn h0 h1 h2 0)
  have he1 := diagonal_candidate_split (by omega : 1≤n) (by decide : 1<3)
    (head122_diagonal_gamma hn h0 h1 h2 1)
  have he2 := diagonal_candidate_split (by omega : 1≤n) (by decide : 2<3)
    (head122_diagonal_gamma hn h0 h1 h2 2)
  have hr0 : rowColourCount n 0 0=q+2 := by
    rw [rowColourCount_formula n 0 0 (by decide),hl0,hl]
    norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.sub_zero]
    omega
  have hr1 : rowColourCount n 0 1=q+1 := by
    rw [rowColourCount_formula n 0 1 (by decide),hl0,hl]
    norm_num only [Nat.reduceMul,Nat.reduceMod]
    omega
  have hr2 : rowColourCount n 0 2=q+1 := by
    rw [rowColourCount_formula n 0 2 (by decide),hl0,hl]
    norm_num only [Nat.reduceMul,Nat.reduceMod]
    omega
  have hc0 : columnColourCount n 0 0=k/3+1 := by
    rw [columnColourCount_formula n 0 0 (by decide),hk]
    norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.sub_zero]
    omega
  have hc1 : columnColourCount n 0 1=k/3 := by
    rw [columnColourCount_formula n 0 1 (by decide),hk]
    norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.reduceAdd]
    omega
  have hc2 : columnColourCount n 0 2≤k/3+1 := by
    rw [columnColourCount_formula n 0 2 (by decide),hk]
    norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.reduceAdd]
    omega
  rw [hr0,hc0] at he0
  rw [hr1,hc1] at he1
  rw [hr2] at he2
  norm_num only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at he0 he1 he2
  simp only [ite_true,ite_false,sub_zero] at he0 he1 he2
  have hg0 := g_le_candidate n 0 (by decide)
  have hg1 := g_le_candidate n 1 (by decide)
  have hg2 := g_le_candidate n 2 (by decide)
  have hz : candidate n 0=g n := by unfold slack at hs0; omega
  have hmin : g (n/6)=candidate (n/6) 0 := by unfold g; omega
  have hd : g n=g (n/6)+k/3+q+2 := by omega
  have ha := selected_axes_card Y
  simp only [if_neg horigin] at ha
  rw [hrow,hcol] at ha
  have hsplit := diagonal_cover_split hY
  exact ⟨hd,by omega⟩

#print axioms failure_first_column_population
#print axioms head122_diagonal_minimum
end Erdos168G1
