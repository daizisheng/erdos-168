import G1.RowDeltaForms

namespace Erdos168G1
open Strip Budgets

set_option maxHeartbeats 500000 in
theorem head212_budget_survivors {n eps : ℕ} {Y : Finset Point}
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (h3 : drop n 3=1+eps) (heps : eps≤1)
    (hs0 : slack n 0=0)
    (hz : selectedRow Y 2≤selectedRow Y 0)
    (hx : selectedRow Y 0≤selectedRow Y 1+1)
    (hb : HB (rowLength n 2) (selectedRow Y 0) (selectedRow Y 1) (selectedRow Y 2)
      (max3 (rowDelta n 1 0-slack n 0) (rowDelta n 1 1-slack n 1) (rowDelta n 1 2-slack n 2))
      (max3 (rowDelta n 2 0-slack n 0) (rowDelta n 2 1-slack n 1) (rowDelta n 2 2-slack n 2))) :
    (rowLength n 2=3*(rowLength n 2/3) ∧
      ((selectedRow Y 0=rowLength n 2/3 ∧ selectedRow Y 1=rowLength n 2/3+1 ∧ selectedRow Y 2=rowLength n 2/3) ∨
       (eps=1 ∧ selectedRow Y 0=rowLength n 2/3+1 ∧ selectedRow Y 1=rowLength n 2/3 ∧ selectedRow Y 2=rowLength n 2/3))) ∨
    (rowLength n 2=3*(rowLength n 2/3)+1 ∧ eps=1 ∧ selectedRow Y 0=rowLength n 2/3+1 ∧ selectedRow Y 1=rowLength n 2/3 ∧ selectedRow Y 2=rowLength n 2/3+1) ∨
    (rowLength n 2=3*(rowLength n 2/3)+2 ∧ selectedRow Y 0=rowLength n 2/3+1 ∧ selectedRow Y 1=rowLength n 2/3+1 ∧ selectedRow Y 2=rowLength n 2/3+1) := by
  obtain ⟨hl0,hl1,_⟩ := head212_lengths h0 h1 h2
  obtain ⟨hd00,hd10⟩ := head212_row_deltas h0 h1 h2 h3 heps 0 (by decide)
  obtain ⟨hd01,hd11⟩ := head212_row_deltas h0 h1 h2 h3 heps 1 (by decide)
  obtain ⟨hd02,hd12⟩ := head212_row_deltas h0 h1 h2 h3 heps 2 (by decide)
  rw [hd00,hd01,hd02,hd10,hd11,hd12,hs0] at hb
  simp only [rowColourCount_formula n 0 0 (by decide),rowColourCount_formula n 0 1 (by decide),
    rowColourCount_formula n 0 2 (by decide),rowColourCount_formula n 1 0 (by decide),
    rowColourCount_formula n 1 1 (by decide),rowColourCount_formula n 1 2 (by decide),hl0,hl1] at hb
  norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.reduceAdd,Nat.sub_zero] at hb
  generalize ht : rowLength n 2=t at hb ⊢
  generalize hd1 : slack n 1=d1 at hb
  generalize hd2 : slack n 2=d2 at hb
  generalize hX : selectedRow Y 0=X at hb hz hx ⊢
  generalize hY : selectedRow Y 1=Y' at hb hx ⊢
  generalize hZ : selectedRow Y 2=Z at hb hz ⊢
  clear h0 h1 h2 h3 hs0 hl0 hl1 hd00 hd01 hd02 hd10 hd11 hd12 ht hd1 hd2 hX hY hZ
  have hq1 : (t+1)/3=t/3+(t%3+1)/3 := by clear hb; omega
  have hq2 : (t+2)/3=t/3+(t%3+2)/3 := by clear hb; omega
  have hq3 : (t+3)/3=t/3+1 := by clear hb; omega
  have hq4 : (t+4)/3=t/3+(t%3+4)/3 := by clear hb; omega
  have hq5 : (t+5)/3=t/3+(t%3+5)/3 := by clear hb; omega
  have ha : (t+3+2-1)/3=(t+4)/3 := by clear hb; omega
  have hb' : (t+3+2-2)/3=(t+3)/3 := by clear hb; omega
  have hc : (t+1+2-1)/3=(t+2)/3 := by clear hb; omega
  have hd : (t+1+2-2)/3=(t+1)/3 := by clear hb; omega
  have he : (t+1+2-0)/3=(t+3)/3 := by clear hb; omega
  have hf : (t+3+2)/3=(t+5)/3 := by clear hb; omega
  have hr : t%3=0 ∨ t%3=1 ∨ t%3=2 := by clear hb; omega
  have hmod : (t+2)%3=(t%3+2)%3 := Nat.add_mod t 2 3
  rw [hmod] at hb
  obtain rfl | rfl : eps=0 ∨ eps=1 := by clear hb; omega
  all_goals rcases hr with hr | hr | hr
  all_goals
    simp only [ha,hb',hc,hd,he,hf,hq1,hq2,hq3,hq4,hq5,hr] at hb
    norm_num only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.cast_add,Nat.cast_one,
      Nat.cast_zero,zero_mul,one_mul,add_zero,sub_zero,Nat.add_zero,Nat.zero_add] at hb
    simp only [ite_true,ite_false,add_zero,sub_zero] at hb
    unfold HB max3 at hb
    clear hq1 hq2 hq3 hq4 hq5 ha hb' hc hd he hf hmod
  · left
    refine ⟨by omega,Or.inl ?_⟩
    omega
  · exfalso
    omega
  · right; right
    exact ⟨by omega,by omega⟩
  · left
    exact ⟨by omega,by omega⟩
  · right; left
    exact ⟨by omega,rfl,by omega⟩
  · right; right
    exact ⟨by omega,by omega⟩

set_option maxHeartbeats 500000 in
theorem head122_budget_survivor {n : ℕ} {Y : Finset Point} (hn : 6912≤n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (hz : selectedRow Y 2<selectedRow Y 0)
    (hb : HB (rowLength n 2) (selectedRow Y 0) (selectedRow Y 1) (selectedRow Y 2)
      (max3 (rowDelta n 1 0-slack n 0) (rowDelta n 1 1-slack n 1) (rowDelta n 1 2-slack n 2))
      (max3 (rowDelta n 2 0-slack n 0) (rowDelta n 2 1-slack n 1) (rowDelta n 2 2-slack n 2))) :
    rowLength n 2=3*(rowLength n 2/3)+1 ∧
    selectedRow Y 0=rowLength n 2/3+1 ∧ selectedRow Y 1=rowLength n 2/3+1 ∧
    selectedRow Y 2=rowLength n 2/3 := by
  obtain ⟨hl0,hl1,_⟩ := head122_lengths h0 h1 h2
  obtain ⟨hd00,hd10⟩ := head122_row_deltas hn h0 h1 h2 0 (by decide)
  obtain ⟨hd01,hd11⟩ := head122_row_deltas hn h0 h1 h2 1 (by decide)
  obtain ⟨hd02,hd12⟩ := head122_row_deltas hn h0 h1 h2 2 (by decide)
  rw [hd00,hd01,hd02,hd10,hd11,hd12] at hb
  simp only [rowColourCount_formula n 0 0 (by decide),rowColourCount_formula n 0 1 (by decide),
    rowColourCount_formula n 0 2 (by decide),rowColourCount_formula n 1 0 (by decide),
    rowColourCount_formula n 1 1 (by decide),rowColourCount_formula n 1 2 (by decide),hl0,hl1] at hb
  norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.reduceAdd,Nat.sub_zero] at hb
  generalize ht : rowLength n 2=t at hb ⊢
  generalize hd0 : slack n 0=d0 at hb
  generalize hd1 : slack n 1=d1 at hb
  generalize hd2 : slack n 2=d2 at hb
  generalize hX : selectedRow Y 0=X at hb hz ⊢
  generalize hY : selectedRow Y 1=Y' at hb ⊢
  generalize hZ : selectedRow Y 2=Z at hb hz ⊢
  clear hn h0 h1 h2 hl0 hl1 hd00 hd01 hd02 hd10 hd11 hd12 ht hd0 hd1 hd2 hX hY hZ
  have hq2 : (t+2)/3=t/3+(t%3+2)/3 := by clear hb; omega
  have hq3 : (t+3)/3=t/3+1 := by clear hb; omega
  have hq4 : (t+4)/3=t/3+(t%3+4)/3 := by clear hb; omega
  have hq5 : (t+5)/3=t/3+(t%3+5)/3 := by clear hb; omega
  have ha : (t+3+2-1)/3=(t+4)/3 := by clear hb; omega
  have hb' : (t+3+2-2)/3=(t+3)/3 := by clear hb; omega
  have hc : (t+2+2-1)/3=(t+3)/3 := by clear hb; omega
  have hd : (t+2+2-2)/3=(t+2)/3 := by clear hb; omega
  have he : (t+2+2-0)/3=(t+4)/3 := by clear hb; omega
  have hf : (t+3+2)/3=(t+5)/3 := by clear hb; omega
  have hr : t%3=0 ∨ t%3=1 ∨ t%3=2 := by clear hb; omega
  rcases hr with hr | hr | hr
  all_goals
    simp only [ha,hb',hc,hd,he,hf,hq2,hq3,hq4,hq5,hr] at hb
    norm_num only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.cast_add,Nat.cast_one,
      Nat.cast_zero,zero_mul,one_mul,add_zero,sub_zero,Nat.add_zero,Nat.zero_add] at hb
    unfold HB max3 at hb
    clear hq2 hq3 hq4 hq5 ha hb' hc hd he hf
    omega

#print axioms head212_budget_survivors
#print axioms head122_budget_survivor
end Erdos168G1
