import G1.LosslessRecurrence

namespace Erdos168G1
open Strip

theorem head121221_missing_strip {n : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y)
    (h1 : drop n 1=2) (h2 : drop n 2=1)
    (hmissing : (rowLength n 2-2,3)∉Y) :
    rowLength n 2+2≤(Y.filter (fun p => p.2<3)).card := by
  have hs := horizontal_strip_lower (by omega : 256≤n) hY
  have hl1 : rowLength n 1=rowLength n 2+2 := by
    have hm := rowLength_mono n (b:=1) (c:=2) (by omega)
    unfold drop at h1
    simp only [Nat.reduceAdd] at h1
    omega
  have hl3 : rowLength n 3=rowLength n 2-1 := by
    have hm := rowLength_mono n (b:=2) (c:=3) (by omega)
    unfold drop at h2
    simp only [Nat.reduceAdd] at h2
    omega
  have hsize : 3≤rowLength n 2 := by
    have hh := (board_rows n 2 2).mp (mem_board.mpr (by norm_num [weight]; omega))
    omega
  by_contra hbad
  have hstrip : (Y.filter (fun p => p.2<3)).card=rowLength n 2+1 := by omega
  obtain ⟨kind,hkind,hshape⟩ := horizontal_shape (by omega : 256≤n)
  have hk : kind=.H122 ∨ kind=.H221 := by
    rcases hkind with rfl | hh | hh
    · have hmem : (1,rowLength n 2+1)∈transpose (board n) := by
        rw [mem_transpose,board_rows,hl1]
        omega
      have hh := (hshape 1 (by decide) (rowLength n 2+1)).mp hmem
      simp only [capExtra] at hh
      omega
    · exact Or.inl hh
    · exact Or.inr hh
  have hout : (3,rowLength n 2-2)∈transpose (board n) := by
    rw [mem_transpose,board_rows,hl3]
    omega
  have hchosen := double_cap_crossing (transpose_cover hY) (by omega : 2≤rowLength n 2) hk hshape
    (by simpa only [transpose_column_card] using hstrip) hout
  exact hmissing ((mem_transpose Y 3 (rowLength n 2-2)).mp hchosen)

#print axioms head121221_missing_strip
end Erdos168G1
