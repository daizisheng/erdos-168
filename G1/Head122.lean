import G1.Head122BottomColour
import G1.Head212
import G1.CrossingExhaustion
import G1.OneSwitchTail

namespace Erdos168G1
open Strip Words

theorem shape_H122 {n : ℕ}
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2) :
    HasStripShape (transpose (board n)) (rowLength n 2) .H122 := by
  obtain ⟨hl0,hl1,_⟩ := head122_lengths h0 h1 h2
  intro a ha b
  rw [mem_transpose,board_rows]
  obtain rfl | rfl | rfl : a=0 ∨ a=1 ∨ a=2 := by omega
  all_goals simp only [capExtra]; omega

/-- The final 122 obstruction, always inside the same colour-maximal minimum. -/
theorem head122_lower_max_min {n : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hm : MaxColourMinimum (board n) Y)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (hg2 : G1At (n/2)) (hg4 : G1At (n/4)) (hg8 : G1At (n/8))
    (hg3 : G1At (n/3)) (hg9 : G1At (n/9)) (hg27 : G1At (n/27))
    (hg162 : G1At (n/162)) : g n≤Y.card := by
  have hY := hm.1.1
  by_contra hbad
  have hfail : Y.card<g n := by omega
  obtain ⟨hcost,hrest,hstrip,hinc⟩ := horizontal_failure (by omega) hY hfail hg27
  have hlen := (large_row_bounds n hn).1
  obtain ⟨_,_,hl3⟩ := head122_lengths h0 h1 h2
  have hm1 : rowLength n 2-1+1=rowLength n 2 := by omega
  have hshape := shape_H122 h0 h1 h2
  have hshape' : HasStripShape (transpose (board n)) (rowLength n 2-1+1) .H122 := by
    rwa [hm1]
  have heq : (Y.filter (fun p => p.2<3)).card=rowLength n 2-1+2 := by omega
  obtain ⟨u,v,huv,hvalid,hwlen,hL,hM,hR,heR,heL,hdouble⟩ :=
    normalized_horizontal hY (rowLength n 2-1) .H122 (Or.inr (Or.inl rfl)) hshape' heq
  simp only [hm1] at hvalid hwlen hL hM hR heR heL hdouble
  obtain ⟨hu,hv,hlastL,hlastR⟩ := hdouble (by simp)
  obtain ⟨_,_,hz⟩ := horizontal_population_inequalities hY (rowLength n 2-1) .H122
    (Or.inr (Or.inl rfl)) hshape' heq
  have hb := same_cover_horizontal_budget hY hcost hstrip hg3 hg9
  obtain ⟨hl,hrow0,hrow1,hrow2⟩ := head122_budget_survivor (by omega) h0 h1 h2
    (hz (Or.inl rfl)) hb
  let q := rowLength n 2/3
  change rowLength n 2=3*q+1 at hl
  change selectedRow Y 0=q+1 at hrow0
  change selectedRow Y 1=q+1 at hrow1
  change selectedRow Y 2=q at hrow2
  have hcL : count .L (horizontalWord Y (rowLength n 2))=q := by omega
  have hcM : count .M (horizontalWord Y (rowLength n 2))=q+1 := by omega
  have hcR : count .R (horizontalWord Y (rowLength n 2))=q := by omega
  obtain ⟨i,j,hij,hword⟩ := balanced_one_switch _ hvalid (by omega) (by omega) hlastL hlastR
  rw [hcL] at hij
  obtain ⟨hs0,horigin,h12,h03⟩ := first_failure_vertical_trace hn hY hfail hg2 hg4 hg8
  obtain ⟨k,hk,hmod,hcol⟩ := failure_first_column_population hn hY hfail hg2 hg4 hg8
  have hdiag := (head122_diagonal_minimum (by omega) hY hcost h0 h1 h2 hs0 horigin
    hl hrow0 hk hmod hcol).2
  have hmissing := head122_omits_z (by omega) hm h0 h1 h2 hl (by omega)
  have hrow3 := head122_fourth_row_exact hn hY h0 h1 h2 hl hstrip hrow0 hdiag hg162
    hmissing horigin h03 h12
  have hno1 := head122_no_bottom_colour (by omega) hY hfail hg27 h0 h1 h2 hl 1 (Or.inl rfl)
  have hno2 := head122_no_bottom_colour (by omega) hY hfail hg27 h0 h1 h2 hl 2 (Or.inr rfl)
  by_cases hi : i=0
  · subst i
    have hj : j=q := by omega
    apply hno2
    apply row3_colour_to_restriction
    exact initial_M_periodic_forced hY (by omega) hshape (by simpa only [capOffset] using hstrip)
      hvalid (by omega) [] (by simpa only [blockPower,List.nil_append,List.append_nil,hj] using hword)
      (by omega)
  by_cases hj : j=0
  · subst j
    have hiq : i=q := by omega
    apply hno1
    apply row3_colour_to_restriction
    exact periodic_M_forced hY (by omega) hshape (by simpa only [capOffset] using hstrip)
      hvalid (by omega) [.M] (by simpa only [blockPower,hiq] using hword) (by omega)
  obtain ⟨tail,htail⟩ := one_switch_suffix i j (by omega)
  have hw : horizontalWord Y (rowLength n 2)=tail++[.R,.L,.M] := hword.trans htail
  have htlen : (tail++[Letter.R,Letter.L,Letter.M]).length=rowLength n 2 := by rw [←hw]; exact hwlen
  have hends := suffix_RLM_positions tail
  rw [htlen] at hends
  have hfirst : first .M (horizontalWord Y (rowLength n 2))=0 := by
    rw [hword]
    exact one_switch_first i j (by omega)
  have hlast : last .M (horizontalWord Y (rowLength n 2))=1 := by rw [hw]; exact hends.2.2
  have exhaust (a : ℕ) (ha : (a,3)∈Y) : (horizontalWord Y (rowLength n 2))[a+1]?=some .M := by
    exact horizontal_crossing_exhaustion hY (by omega) hshape
      (by simpa only [capOffset] using hstrip) hvalid
      (fun a ha => (board_rows n a 3).mpr (by omega)) (by omega) a ha
  have hleft : (rowLength n 2-4,3)∉Y := by
    intro hh
    have hf := exhaust _ hh
    have hx : rowLength n 2-4+1=rowLength n 2-3 := by omega
    rw [hw,hx,hends.1] at hf
    cases hf
  have hright : (rowLength n 2-3,3)∉Y := by
    intro hh
    have hf := exhaust _ hh
    have hx : rowLength n 2-3+1=rowLength n 2-2 := by omega
    rw [hw,hx,hends.2.1] at hf
    cases hf
  have h4 := (head122_rows45 (by omega) h0 h1 h2).1
  have hcorner := hY.2 (rowLength n 2-4) 3
    ((board_rows n _ _).mpr (by omega))
    ((board_rows n _ _).mpr (by omega))
    ((board_rows n _ _).mpr (by simp only [Nat.reduceAdd]; omega))
  have hx : rowLength n 2-4+1=rowLength n 2-3 := by omega
  simp only [hx,Nat.reduceAdd] at hcorner
  rcases hcorner with hh | hh | hh
  · exact hleft hh
  · exact hright hh
  · exact hmissing hh

#print axioms head122_lower_max_min
end Erdos168G1
