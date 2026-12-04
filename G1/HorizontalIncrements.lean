import G1.RowCounts

namespace Erdos168G1

theorem raw_three_rows (n c : ℕ) (hc : c<3) :
    (candidate n c : ℤ)=(candidate (n/27) c : ℤ)+
      (rowColourCount n 0 c+rowColourCount n 1 c+rowColourCount n 2 c : ℕ)+
      gamma (n/27) c-gamma n c := by
  have hh := candidate_rows_split n 3 c hc
  have hm : (c+2*3)%3=c := by omega
  rw [hm,removedRows_three] at hh
  simpa only [show 3^3=27 from rfl] using hh

theorem horizontal_121_221_candidate {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=1 ∨ drop n 0=2) (h1 : drop n 1=2) (h2 : drop n 2=1)
    (c : ℕ) (hc : c<3) : candidate n c=candidate (n/27) c+rowLength n 2+2 := by
  have h3 := head121_221_tail hn h1 h2
  have h01 := rowLength_mono n (b:=0) (c:=1) (by omega)
  have h12 := rowLength_mono n (b:=1) (c:=2) (by omega)
  have h23 := rowLength_mono n (b:=2) (c:=3) (by omega)
  have hp : 3≤rowLength n 2 := by
    have hh := (board_rows n 2 2).mp (mem_board.mpr (by norm_num [weight]; omega))
    omega
  have he := raw_three_rows n c hc
  rw [rowColourCount_formula n 0 c hc,rowColourCount_formula n 1 c hc,
    rowColourCount_formula n 2 c hc] at he
  have hgc := gamma_row_cut n 3 c
  simp only [show 3^3=27 from rfl,h3,ite_true] at hgc
  rw [hgc] at he
  rcases h0 with h0 | h0
  · have hgp : gamma n c=0 := by simp [gamma,h0,h1,h2]
    rw [hgp] at he
    have hl0 : rowLength n 0=rowLength n 2+3 := by unfold drop at h0 h1; simp only [Nat.reduceAdd] at *; omega
    have hl1 : rowLength n 1=rowLength n 2+2 := by unfold drop at h1; simp only [Nat.reduceAdd] at *; omega
    have hl3 : rowLength n 3=rowLength n 2-1 := by unfold drop at h2; simp only [Nat.reduceAdd] at h2; omega
    rw [hl0,hl1,hl3] at he
    obtain rfl | rfl | rfl : c=0 ∨ c=1 ∨ c=2 := by omega
    all_goals norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.sub_zero] at he
    all_goals split_ifs at he <;> omega
  · have hgp : gamma n c=if c=(rowLength n 0-1)%3 then 1 else 0 := by simp only [gamma,h0,ite_true]
    rw [hgp] at he
    have hl0 : rowLength n 0=rowLength n 2+4 := by unfold drop at h0 h1; simp only [Nat.reduceAdd] at *; omega
    have hl1 : rowLength n 1=rowLength n 2+2 := by unfold drop at h1; simp only [Nat.reduceAdd] at *; omega
    have hl3 : rowLength n 3=rowLength n 2-1 := by unfold drop at h2; simp only [Nat.reduceAdd] at h2; omega
    rw [hl0,hl1,hl3] at he
    obtain rfl | rfl | rfl : c=0 ∨ c=1 ∨ c=2 := by omega
    all_goals norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.sub_zero] at he
    all_goals split_ifs at he <;> omega

theorem horizontal_122_candidate {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (c : ℕ) (hc : c<3) :
    candidate n c=candidate (n/27) c+rowLength n 2+1+
      (if c=(rowLength n 2+2)%3 then 1 else 0) := by
  obtain ⟨h3,h4,h5⟩ := head122_tail hn h0 h1 h2
  have h01 := rowLength_mono n (b:=0) (c:=1) (by omega)
  have h12 := rowLength_mono n (b:=1) (c:=2) (by omega)
  have h23 := rowLength_mono n (b:=2) (c:=3) (by omega)
  have hp : 3≤rowLength n 2 := by
    have hh := (board_rows n 2 2).mp (mem_board.mpr (by norm_num [weight]; omega))
    omega
  have hl0 : rowLength n 0=rowLength n 2+3 := by unfold drop at h0 h1; simp only [Nat.reduceAdd] at *; omega
  have hl1 : rowLength n 1=rowLength n 2+2 := by unfold drop at h1; simp only [Nat.reduceAdd] at *; omega
  have hgc : gamma (n/27) c=0 := by
    have hh := gamma_row_cut n 3 c
    simpa [h3,h4,h5] using hh
  have hgp : gamma n c=if c=(rowLength n 2+3)%3 then 1 else 0 := by simp [gamma,h0,h1,h2,hl0]
  have he := raw_three_rows n c hc
  rw [rowColourCount_formula n 0 c hc,rowColourCount_formula n 1 c hc,
    rowColourCount_formula n 2 c hc,hl0,hl1,hgc,hgp] at he
  obtain rfl | rfl | rfl : c=0 ∨ c=1 ∨ c=2 := by omega
  all_goals norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.sub_zero] at he
  all_goals split_ifs at he ⊢ <;> omega

theorem horizontal_212_raw {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (c : ℕ) (hc : c<3) :
    candidate n c=rowLength n 2+1+(colourPoints (board (n/27)) c).card := by
  have h01 := rowLength_mono n (b:=0) (c:=1) (by omega)
  have h12 := rowLength_mono n (b:=1) (c:=2) (by omega)
  have hl0 : rowLength n 0=rowLength n 2+3 := by unfold drop at h0 h1; simp only [Nat.reduceAdd] at *; omega
  have hl1 : rowLength n 1=rowLength n 2+1 := by unfold drop at h1; simp only [Nat.reduceAdd] at *; omega
  have hgp : gamma n c=if c=(rowLength n 2+2)%3 then 1 else 0 := by
    simp only [gamma,h0,ite_true]
    rw [hl0]
    congr 2
  have he := raw_three_rows n c hc
  have hsafe := gamma_le_colour (n/27) c
  rw [rowColourCount_formula n 0 c hc,rowColourCount_formula n 1 c hc,
    rowColourCount_formula n 2 c hc,hl0,hl1,hgp] at he
  unfold candidate at he ⊢
  obtain rfl | rfl | rfl : c=0 ∨ c=1 ∨ c=2 := by omega
  all_goals norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.sub_zero] at he
  all_goals split_ifs at he <;> omega

#print axioms horizontal_121_221_candidate
#print axioms horizontal_212_raw
end Erdos168G1
