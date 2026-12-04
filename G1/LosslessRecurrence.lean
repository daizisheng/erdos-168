import G1.StripBoundary
import G1.HorizontalFailure

namespace Erdos168G1
open Strip

/-- The 121/221 recurrence, including Q11-sized boards. It pays the forced
dead point in the SAME upper restriction, without selecting a new minimum. -/
theorem head121_221_lower_recurrence {n : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hg : G1At (n/27))
    (h1 : drop n 1=2) (h2 : drop n 2=1) :
    g (n/27)+rowLength n 2+2≤Y.card := by
  have hs := horizontal_strip_lower (by omega : 256≤n) hY
  have hr := hg.2 _ (by simpa using restricted_isCover hY 0 3)
  have hsplit := cover_split hY 0 3
  simp only [Nat.zero_le,true_and,not_le] at hsplit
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
  have hrest : (restrictedCover n Y 0 3).card=g (n/27) := by omega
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
  rw [mem_transpose] at hchosen
  have hcutrow0 : rowLength (n/27) 0=rowLength n 3 := by
    have hh := rowLength_cut n 0 3 0
    simpa using hh
  have hcutrow1 : rowLength (n/27) 1=rowLength n 4 := by
    have hh := rowLength_cut n 0 3 1
    simpa using hh
  have h3 := head121_221_tail hn h1 h2
  have h34 : rowLength n 4+2=rowLength n 3 := by
    have hm := rowLength_mono n (b:=3) (c:=4) (by omega)
    unfold drop at h3
    simp only [Nat.reduceAdd] at h3
    omega
  have hdead := drop_two_dead (board_rows (n/27)) (by rw [hcutrow0,hcutrow1]; exact h34)
  have hcoord : rowLength (n/27) 0-1=rowLength n 2-2 := by rw [hcutrow0,hl3]; omega
  have hselected : (rowLength (n/27) 0-1,0)∈restrictedCover n Y 0 3 := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,?_⟩
    · apply (shift_mem_board n 0 3 _).mp
      simpa only [shift,Nat.add_zero,Nat.zero_add,hcoord] using hY.1 hchosen
    · simpa only [shift,Nat.add_zero,Nat.zero_add,hcoord] using hchosen
  have hdeleted := erase_cornerless (by simpa using restricted_isCover hY 0 3) hdead
  have hlower := hg.2 _ hdeleted
  have hcard := Finset.card_erase_add_one hselected
  omega

theorem head121_221_lower {n : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hg : G1At (n/27))
    (h1 : drop n 1=2) (h2 : drop n 2=1) : g n≤Y.card := by
  have hh := head121_221_lower_recurrence hn hY hg h1 h2
  have hi := (horizontal_increment hn).2
  omega

#print axioms head121_221_lower_recurrence
#print axioms head121_221_lower
end Erdos168G1
