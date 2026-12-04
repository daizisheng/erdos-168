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

theorem head122_omits_z {n q : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hm : MaxColourMinimum (board n) Y)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (hl : rowLength n 2=3*q+1) (hlen : 5≤rowLength n 2) :
    (rowLength n 2-4,4)∉Y := by
  obtain ⟨_,_,hl3⟩ := head122_lengths h0 h1 h2
  obtain ⟨h4,h5⟩ := head122_rows45 hn h0 h1 h2
  have hd := head122_tip_dominated hlen (board_rows n) h4 h5
  apply max_min_omits_dominated hm (q:=(rowLength n 2-4,3))
  · rw [board_rows]; omega
  · unfold colour
    dsimp only
    omega
  · unfold colour
    dsimp only
    omega
  · exact hd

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

theorem head122_fourth_row_exact {n q : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (hl : rowLength n 2=3*q+1)
    (hstrip : (Y.filter (fun p => p.2<3)).card=rowLength n 2+1)
    (hrow : selectedRow Y 0=q+1)
    (hdiag : (restrictedCover n Y 1 1).card=g (n/6))
    (hg14 : G1At (n/162))
    (hmissing : (rowLength n 2-4,4)∉Y)
    (horigin : (0,0)∉Y) (h03 : (0,3)∉Y)
    (h12 : ((0,1)∈Y ∧ (0,2)∉Y) ∨ ((0,1)∉Y ∧ (0,2)∈Y)) :
    selectedRow Y 3=q := by
  have hq := q11_above_short_recurrence n hn
  obtain ⟨_,hd1,hd2,hlen⟩ := head122_diagonal_geometry hn h0 h1 h2
  have hp := (large_row_bounds n hn).1
  have hcut : IsCover (board (n/6)) (restrictedCover n Y 1 1) := by
    simpa using restricted_isCover hY 1 1
  have hm : (rowLength (n/6) 2-2,3)∉restrictedCover n Y 1 1 := by
    intro hh
    have hy := (Finset.mem_filter.mp hh).2
    have he : shift 1 1 (rowLength (n/6) 2-2,3)=(rowLength n 2-4,4) := by
      apply Prod.ext <;> simp only [shift] <;> omega
    exact hmissing (he ▸ hy)
  have hlow := head121221_missing_strip hq hcut hd1 hd2 hm
  have hc : (n/6)/27=n/162 := by rw [Nat.div_div_eq_div_mul]
  have hu := (horizontal_increment hq).2
  rw [hc] at hu
  have hr := lower_from_restriction (x:=0) (y:=3) hcut (by simpa only [Nat.pow_zero,Nat.one_mul,show 3^3=27 from rfl,hc] using hg14)
  simp only [Nat.pow_zero,Nat.one_mul,show 3^3=27 from rfl,hc,Nat.zero_le,true_and,not_le] at hr
  rw [hdiag] at hr
  have hs : ((restrictedCover n Y 1 1).filter (fun p => p.2<3)).card=rowLength n 2-1 := by omega
  have htransfer := diagonal_three_row_card hY horigin h03 h12
  rw [hs,hrow] at htransfer
  have hsum := selected_rows_succ Y 3
  simp only [Nat.reduceAdd] at hsum
  rw [hstrip] at hsum
  omega

#print axioms head122_omits_z
#print axioms head122_fourth_row_exact
end Erdos168G1
