import G1.FourthRowBudget
import G1.HorizontalPeriodicTrace
import G1.OriginalVerticalTrace

namespace Erdos168G1
open Strip Words

theorem shape_H212 {n : ℕ}
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2) :
    HasStripShape (transpose (board n)) (rowLength n 2) .H212 := by
  obtain ⟨hl0,hl1,_⟩ := head212_lengths h0 h1 h2
  intro a ha b
  rw [mem_transpose,board_rows]
  obtain rfl | rfl | rfl : a=0 ∨ a=1 ∨ a=2 := by omega
  all_goals simp only [capExtra]; omega

theorem upper_dead_not_selected {n : ℕ} {Y : Finset Point}
    (hY : IsCover (board n) Y) (h3 : drop n 3=2)
    (hg : G1At (n/27)) (hr : (restrictedCover n Y 0 3).card=g (n/27)) :
    (rowLength n 3-1,3)∉Y := by
  have hcut0 : rowLength (n/27) 0=rowLength n 3 := by
    simpa using rowLength_cut n 0 3 0
  have hcut1 : rowLength (n/27) 1=rowLength n 4 := by
    simpa using rowLength_cut n 0 3 1
  have hm := rowLength_mono n (b:=3) (c:=4) (by omega)
  have hl : rowLength n 4+2=rowLength n 3 := by
    unfold drop at h3
    simp only [Nat.reduceAdd] at h3
    omega
  have hdead := drop_two_dead (board_rows (n/27)) (by rw [hcut0,hcut1]; exact hl)
  intro hp
  have hsel : (rowLength (n/27) 0-1,0)∈restrictedCover n Y 0 3 := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,?_⟩
    · apply (shift_mem_board n 0 3 _).mp
      simpa only [shift,Nat.add_zero,Nat.zero_add,hcut0] using hY.1 hp
    · simpa only [shift,Nat.add_zero,Nat.zero_add,hcut0] using hp
  have herase := erase_cornerless (by simpa using restricted_isCover hY 0 3) hdead
  have hlow := hg.2 _ herase
  have hc := Finset.card_erase_add_one hsel
  omega

theorem head212_lower_with_zero_slack {n : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y)
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (hs0 : slack n 0=0)
    (hg1 : G1At (n/3)) (hg2 : G1At (n/9))
    (hg3 : G1At (n/27)) (hg4 : G1At (n/81)) : g n≤Y.card := by
  by_contra hbad
  have hfail : Y.card<g n := by omega
  obtain ⟨hcost,hrest,hstrip,hinc⟩ := horizontal_failure hn hY hfail hg3
  obtain ⟨hl0,hl1,hl3⟩ := head212_lengths h0 h1 h2
  have hlen : 6≤rowLength n 2 := by
    have hh := (board_rows n 5 2).mp (mem_board.mpr (by norm_num [weight]; omega))
    omega
  have hm : rowLength n 2-1+1=rowLength n 2 := by omega
  have hshape := shape_H212 h0 h1 h2
  have hshape' : HasStripShape (transpose (board n)) (rowLength n 2-1+1) .H212 := by
    rwa [hm]
  have heq : (Y.filter (fun p => p.2<3)).card=rowLength n 2-1+2 := by omega
  obtain ⟨u,v,huv,hv,hwlen,hL,hM,hR,heR,heL,_⟩ :=
    normalized_horizontal hY (rowLength n 2-1) .H212 (Or.inl rfl) hshape' heq
  simp only [hm] at hv hwlen hL hM hR heR heL
  obtain ⟨hz,hx,_⟩ := horizontal_population_inequalities hY (rowLength n 2-1) .H212
    (Or.inl rfl) hshape' heq
  have hb := same_cover_horizontal_budget hY hcost hstrip hg1 hg2
  have hf := horizontal_crossing_count hY (by omega : 2≤rowLength n 2) hshape
    (by simpa only [capOffset] using hstrip) hv (fun a ha => (board_rows n a 3).mpr (by omega))
  obtain ⟨eps,heps,he3⟩ : ∃ eps : ℕ, eps≤1 ∧ drop n 3=1+eps := by
    rcases head212_tail hn h0 h1 h2 with h | h
    · exact ⟨0,by decide,by omega⟩
    · exact ⟨1,by decide,by omega⟩
  have hcases := head212_budget_survivors h0 h1 h2 he3 heps hs0 hz hx hb
  obtain ⟨hrow0,hrow2⟩ := head212_fourth_residue_bounds hn hY hcost hstrip hg4 hs0 h0 h1 h2 he3 heps
  have hno1 := head212_no_bottom_colour hn hY hfail hg3 h0 h1 h2 1 (by decide)
  have hno2 := head212_no_bottom_colour hn hY hfail hg3 h0 h1 h2 2 (by decide)
  have force1 (q : ℕ) (tail : List Words.Letter)
      (hw : horizontalWord Y (rowLength n 2)=blockPower q++tail)
      (hwidth : rowLength n 3≤3*q+1) : False := by
    apply hno1
    apply row3_colour_to_restriction
    exact periodic_M_forced hY (by omega) hshape (by simpa only [capOffset] using hstrip)
      hv (by omega) tail hw hwidth
  have force2 (q : ℕ) (tail : List Words.Letter)
      (hw : horizontalWord Y (rowLength n 2)=.M::(blockPower q++tail))
      (hwidth : rowLength n 3≤3*q+2) : False := by
    apply hno2
    apply row3_colour_to_restriction
    exact initial_M_periodic_forced hY (by omega) hshape (by simpa only [capOffset] using hstrip)
      hv (by omega) tail hw hwidth
  rcases hcases with ⟨hr,hcs⟩ | ⟨hr,hep,hX,hY',hZ⟩ | ⟨hr,hX,hY',hZ⟩
  · have hbound := hrow0 (by omega)
    have hc : (count .L (horizontalWord Y (rowLength n 2))+u=rowLength n 2/3 ∧
        count .M (horizontalWord Y (rowLength n 2))+v=rowLength n 2/3+1 ∧
        count .R (horizontalWord Y (rowLength n 2))=rowLength n 2/3) ∨
        (count .L (horizontalWord Y (rowLength n 2))+u=rowLength n 2/3+1 ∧
        count .M (horizontalWord Y (rowLength n 2))+v=rowLength n 2/3 ∧
        count .R (horizontalWord Y (rowLength n 2))=rowLength n 2/3) := by
      rcases hcs with hh | hh <;> omega
    rcases head212_j0_words (rowLength n 2/3) u v (by omega) _ hv huv heL heR hc (by omega) with hw | hw
    · exact force1 _ [] (by simpa only [List.append_nil] using hw) (by omega)
    · exact force2 _ [.R,.L] hw (by omega)
  · have hw := head212_j1_word (rowLength n 2/3) u v _ hv huv (by omega) (by omega) (by omega) heL heR
    have he : drop n 3=2 := by omega
    have hdead := upper_dead_not_selected hY he hg3 hrest
    apply hdead
    have hi : rowLength n 2-2<3*(rowLength n 2/3) := by omega
    have hword : (horizontalWord Y (rowLength n 2))[rowLength n 2-2]?=some .M := by
      rw [hw,List.getElem?_append_left (by rw [Words.blockPower_length]; exact hi)]
      exact blockPower_M_mod _ _ hi (by omega)
    have hpoint : (rowLength n 2-2-1,3)∈board n := by rw [board_rows]; omega
    have hh := horizontal_internal_M_forced hY (by omega) hshape
      (by simpa only [capOffset] using hstrip) hv (rowLength n 2-2) (by omega) (by omega) hword hpoint
    have heq : rowLength n 2-2-1=rowLength n 3-1 := by omega
    simpa only [heq] using hh
  · have hbound := hrow2 (by omega)
    rcases head212_j2_words (rowLength n 2/3) u v _ hv huv (by omega) (by omega) (by omega)
      heL heR (by omega) with hw | hw
    · exact force1 _ [.R,.L] hw (by omega)
    · exact force2 _ [.R] hw (by omega)

theorem head212_lower {n : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y)
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (hg2 : G1At (n/2)) (hg4 : G1At (n/4)) (hg8 : G1At (n/8))
    (hg3 : G1At (n/3)) (hg9 : G1At (n/9)) (hg27 : G1At (n/27)) (hg81 : G1At (n/81)) :
    g n≤Y.card := by
  by_contra hb
  have hfail : Y.card<g n := by omega
  have hs := (first_failure_vertical_trace hn hY hfail hg2 hg4 hg8).1
  have hh := head212_lower_with_zero_slack (by omega) hY h0 h1 h2 hs hg3 hg9 hg27 hg81
  omega

#print axioms head212_lower
end Erdos168G1
