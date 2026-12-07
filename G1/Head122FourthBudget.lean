import G1.Head122Geometry

/-! Paper §6.6, Lemma `lem:fourth` (fourth-row budget): in head 122,
`X₃ + [z ∈ Y] ≤ q` with `z = (m-4,4)`. No extremal choice of the failure is used. -/

namespace Erdos168G1

/-- `z` is the last point of the bottom row of `D_{n_{1,4}}`, and it is cornerless there. -/
theorem head122_z_cornerless {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2) :
    rowLength (n/162) 0=rowLength n 2-4 ∧
      Cornerless (board (n/162)) (rowLength (n/162) 0-1,0) := by
  obtain ⟨h4,h5⟩ := head122_rows45 hn h0 h1 h2
  have hc0 := rowLength_cut n 1 4 0
  have hc1 := rowLength_cut n 1 4 1
  norm_num only [Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] at hc0 hc1
  have hp := (board_rows n 5 2).mp (mem_board.mpr (by norm_num [weight]; omega))
  refine ⟨by omega,drop_two_dead (board_rows (n/162)) (by omega)⟩

theorem head122_fourth_budget {n q : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (hl : rowLength n 2=3*q+1)
    (hstrip : (Y.filter (fun p => p.2<3)).card=rowLength n 2+1)
    (hrow : selectedRow Y 0=q+1)
    (hdiag : (restrictedCover n Y 1 1).card=g (n/6))
    (hg14 : G1At (n/162))
    (horigin : (0,0)∉Y) (h03 : (0,3)∉Y)
    (h12 : ((0,1)∈Y ∧ (0,2)∉Y) ∨ ((0,1)∉Y ∧ (0,2)∈Y)) :
    selectedRow Y 3+(if (rowLength n 2-4,4)∈Y then 1 else 0)≤q := by
  have hq := q11_above_short_recurrence n hn
  obtain ⟨_,_,_,hlen⟩ := head122_diagonal_geometry hn h0 h1 h2
  have hp := (large_row_bounds n hn).1
  obtain ⟨hz0,hdead⟩ := head122_z_cornerless (by omega) h0 h1 h2
  have hcut : IsCover (board (n/6)) (restrictedCover n Y 1 1) := by
    simpa using restricted_isCover hY 1 1
  have hc : (n/6)/27=n/162 := by rw [Nat.div_div_eq_div_mul]
  -- the restriction of `R_{1,1}(Y)` above its first three rows covers `D_{n_{1,4}}`
  have hcov' : IsCover (board (n/162))
      (restrictedCover (n/6) (restrictedCover n Y 1 1) 0 3) := by
    have hh := restricted_isCover hcut 0 3
    simpa only [Nat.pow_zero,Nat.one_mul,show 3^3=27 from rfl,hc] using hh
  have hsplit := cover_split hcut 0 3
  simp only [Nat.zero_le,true_and,not_le] at hsplit
  have hlow : g (n/162)+(if (rowLength n 2-4,4)∈Y then 1 else 0)≤
      (restrictedCover (n/6) (restrictedCover n Y 1 1) 0 3).card := by
    split_ifs with hz
    · have hsel : (rowLength (n/162) 0-1,0)∈
          restrictedCover (n/6) (restrictedCover n Y 1 1) 0 3 := by
        apply Finset.mem_filter.mpr
        refine ⟨?_,?_⟩
        · simpa only [Nat.pow_zero,Nat.one_mul,show 3^3=27 from rfl,hc] using
            (board_rows (n/162) _ 0).mpr (by omega)
        · apply Finset.mem_filter.mpr
          refine ⟨?_,?_⟩
          · apply (board_rows (n/6) _ _).mpr
            have hc3 := rowLength_cut n 1 1 3
            norm_num only [Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] at hc3
            obtain ⟨h4,_⟩ := head122_rows45 (by omega) h0 h1 h2
            simp only [shift,Nat.zero_add,Nat.add_zero]
            omega
          · have he : shift 1 1 (shift 0 3 (rowLength (n/162) 0-1,0))=(rowLength n 2-4,4) := by
              apply Prod.ext <;> simp only [shift] <;> omega
            rw [he]; exact hz
      have herase := erase_cornerless hcov' hdead
      have hl' := hg14.2 _ herase
      have hc' := Finset.card_erase_add_one hsel
      omega
    · have hl' := hg14.2 _ hcov'
      omega
  -- `g(n_{1,1}) ≤ g(n_{1,4}) + (m-3) + 2`
  have hu := (horizontal_increment hq).2
  rw [hc] at hu
  have htransfer := diagonal_three_row_card hY horigin h03 h12
  rw [hrow] at htransfer
  have hsum := selected_rows_succ Y 3
  simp only [Nat.reduceAdd] at hsum
  rw [hstrip] at hsum
  split_ifs at hlow ⊢ <;> omega

#print axioms head122_fourth_budget
end Erdos168G1
