import G1.VerticalWord

namespace Erdos168G1
open Strip Budgets

theorem shape_colSize {n k : ℕ} {kind : CapKind} (hs : HasStripShape (board n) k kind)
    (a : ℕ) (ha : a<3) : colSize n a=k+capExtra kind a := by
  have h1 := hs a ha (colSize n a)
  have h2 := hs a ha (k+capExtra kind a)
  rw [col_mem_iff] at h1 h2
  omega

theorem actual_vertical_budget {n k : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y) (hcost : Y.card+1=g n)
    (hk : 0<k) (kind : CapKind) (hkind : kind=.B ∨ kind=.C)
    (hshape : HasStripShape (board n) k kind) (heq : (Y.filter (fun p => p.1<3)).card=k)
    (hg1 : G1At (n/2)) (hg2 : G1At (n/4)) :
    VB k (selectedColumn Y 0) (selectedColumn Y 1) (selectedColumn Y 2)
      (max3 ((removedColumns n 1 0 : ℤ)-slack n 0)
        ((removedColumns n 1 1 : ℤ)-slack n 1) ((removedColumns n 1 2 : ℤ)-slack n 2))
      (max3 ((removedColumns n 2 0 : ℤ)-slack n 0)
        ((removedColumns n 2 1 : ℤ)-slack n 1) ((removedColumns n 2 2 : ℤ)-slack n 2)) := by
  obtain ⟨hr,hs⟩ := normalized_vertical_balance hY k hk kind hkind hshape heq
  obtain ⟨h1,h2⟩ := same_cover_column_budgets hn hY hcost heq hg1 hg2
  have hd1 := column_candidate_difference n 1 hn (Or.inl rfl)
  have hd2 := column_candidate_difference n 2 hn (Or.inr (Or.inl rfl))
  norm_num at hd1 hd2
  unfold VB
  omega

-- Six universal Presburger branches in one declaration. The process is still
-- bounded externally by the unchanged 60-second / 2-GiB sandbox.
set_option maxHeartbeats 500000 in
theorem vertical_budget_survivors {n k : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y) (hcost : Y.card+1=g n)
    (hk : 0<k) (kind : CapKind) (hkind : kind=.B ∨ kind=.C)
    (hshape : HasStripShape (board n) k kind) (heq : (Y.filter (fun p => p.1<3)).card=k)
    (hg1 : G1At (n/2)) (hg2 : G1At (n/4)) :
    slack n 0=0 ∧ selectedColumn Y 0=selectedColumn Y 2 ∧
    ((k=3*(k/3) ∧ selectedColumn Y 0=k/3 ∧ selectedColumn Y 1=k/3) ∨
     (kind=.C ∧ k=3*(k/3)+1 ∧ selectedColumn Y 0=k/3 ∧ selectedColumn Y 1=k/3+1)) := by
  have hb := actual_vertical_budget hn hY hcost hk kind hkind hshape heq hg1 hg2
  have h0 := shape_colSize hshape 0 (by decide)
  have h1 := shape_colSize hshape 1 (by decide)
  simp only [removedColumns_one,removedColumns_two,
    columnColourCount_formula n 0 0 (by decide),columnColourCount_formula n 0 1 (by decide),
    columnColourCount_formula n 0 2 (by decide),columnColourCount_formula n 1 0 (by decide),
    columnColourCount_formula n 1 1 (by decide),columnColourCount_formula n 1 2 (by decide),h0,h1] at hb
  have hr : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  generalize hd0 : slack n 0=d0 at hb ⊢
  generalize hd1 : slack n 1=d1 at hb
  generalize hd2 : slack n 2=d2 at hb
  generalize hl : selectedColumn Y 0=l at hb ⊢
  generalize hm : selectedColumn Y 1=mid at hb ⊢
  generalize hr' : selectedColumn Y 2=r at hb ⊢
  clear hn hY hcost hk hshape heq hg1 hg2 h0 h1 hd0 hd1 hd2 hl hm hr'
  have hq0 : (k+1+2-0)/3=(k+3)/3 := by omega
  have hq1 : (k+1+2-2)/3=(k+1)/3 := by omega
  have hq2 : (k+1+2-1)/3=(k+2)/3 := by omega
  have hq3 : (k+0+2-1)/3=(k+1)/3 := by omega
  have hq4 : (k+0+2-0)/3=(k+2)/3 := by omega
  have hq5 : (k+0+2-2)/3=k/3 := by omega
  have hd1 : (k+1)/3=k/3+(k%3+1)/3 := by omega
  have hd2 : (k+2)/3=k/3+(k%3+2)/3 := by omega
  have hd3 : (k+3)/3=k/3+1 := by omega
  rcases hkind with rfl | rfl <;> rcases hr with hr | hr | hr
  all_goals
    unfold VB max3 at hb
    norm_num only [capExtra,Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod] at hb
    simp only [hq0,hq1,hq2,hq3,hq4,hq5,hd1,hd2,hd3,hr] at hb
    norm_num only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_zero] at hb
    simp only [reduceCtorEq,true_and,false_and,or_false]
    omega

#print axioms vertical_budget_survivors
end Erdos168G1
