import G1.DiagonalStripCounts

namespace Erdos168G1

theorem head122_rows45 {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2) :
    rowLength n 4=rowLength n 2-3 ∧ rowLength n 5=rowLength n 2-5 := by
  obtain ⟨_,_,hl3⟩ := head122_lengths h0 h1 h2
  obtain ⟨h3,h4,_⟩ := head122_tail hn h0 h1 h2
  have h34 := rowLength_mono n (b:=3) (c:=4) (by omega)
  have h45 := rowLength_mono n (b:=4) (c:=5) (by omega)
  unfold drop at h3 h4
  simp only [Nat.reduceAdd] at h3 h4
  omega

theorem head122_diagonal_geometry {n : ℕ} (hn : 55296<n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2) :
    drop (n/6) 0=2 ∧ drop (n/6) 1=2 ∧ drop (n/6) 2=1 ∧
      rowLength (n/6) 2=rowLength n 2-3 := by
  have hp := large_row_bounds n hn
  obtain ⟨_,_,hl3⟩ := head122_lengths h0 h1 h2
  obtain ⟨h3,_,_⟩ := head122_tail (by omega) h0 h1 h2
  have hm24 := rowLength_mono n (b:=2) (c:=4) (by omega)
  have hm34 := rowLength_mono n (b:=3) (c:=4) (by omega)
  have hd0 := drop_cut n 1 1 0 (by simpa using (show 1≤rowLength n 2 from by omega))
  have hd1 := drop_cut n 1 1 1 (by simpa using (show 1≤rowLength n 3 from by omega))
  have hd2 := drop_cut n 1 1 2 (by simpa using (show 1≤rowLength n 4 from by omega))
  have hl := rowLength_cut n 1 1 2
  norm_num only [Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] at hd0 hd1 hd2 hl
  exact ⟨hd0.trans h1,hd1.trans h2,hd2.trans h3,by omega⟩

#print axioms head122_diagonal_geometry
end Erdos168G1
