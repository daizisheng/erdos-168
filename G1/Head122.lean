import G1.Head122BottomColour
import G1.Head122FourthBudget
import G1.Head212
import G1.CrossingExhaustion
import G1.OneSwitchTail
import G1.OriginalVerticalTrace

namespace Erdos168G1
open Strip Words

/-- Paper Proposition `prop:122`: there is no failure with head `122`. -/
theorem head122_lower {n : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (hg2 : G1At (n/2)) (hg4 : G1At (n/4)) (hg8 : G1At (n/8))
    (hg3 : G1At (n/3)) (hg9 : G1At (n/9)) (hg27 : G1At (n/27))
    (hg162 : G1At (n/162)) : g n≤Y.card := by
  by_contra hbad
  have hfail : Y.card<g n := by omega
  obtain ⟨hcost,hrest,hstrip,hinc⟩ := horizontal_failure (by omega) hY hfail hg27
  have hlen := (large_row_bounds n hn).1
  obtain ⟨_,_,hl3⟩ := head122_lengths h0 h1 h2
  have hm1 : rowLength n 2-1+1=rowLength n 2 := by omega
  -- Y covers the strip board, which is of type H (paper §5, §6.4)
  have hS := strip_cover_at_equality (by omega) hY hstrip
  have hsb3 (a : ℕ) (ha : (a,3)∈board n) : (a,3)∈stripBoard n := (stripBoard_row (by decide)).mpr ha
  have hshape := shape_H (by omega : 256≤n) (by omega)
  have hshape' : HasStripShape (transpose (stripBoard n)) (rowLength n 2-1+1) .H := by
    rwa [hm1]
  have heq : (Y.filter (fun p => p.2<3)).card=rowLength n 2-1+2 := by omega
  obtain ⟨u,v,huv,hvalid,hwlen,hL,hM,hR,heR,heL,hdouble⟩ :=
    normalized_horizontal hS (rowLength n 2-1) .H (Or.inr rfl) hshape' heq
  simp only [hm1] at hvalid hwlen hL hM hR heR heL hdouble
  obtain ⟨hu,hv,hlastL,hlastR⟩ := hdouble trivial
  obtain ⟨_,_,hz⟩ := horizontal_population_inequalities hS (rowLength n 2-1) .H
    (Or.inr rfl) hshape' heq
  have hb := same_cover_horizontal_budget hY hcost hstrip hg3 hg9
  obtain ⟨hl,hrow0,hrow1,hrow2⟩ := head122_budget_survivor (by omega) h0 h1 h2
    (hz rfl) hb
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
  -- Lemma lem:fourth
  have hfourth := head122_fourth_budget hn hY h0 h1 h2 hl hstrip hrow0 hdiag hg162
    horigin h03 h12
  have hno1 := head122_no_bottom_colour (by omega) hY hfail hg27 h0 h1 h2 hl 1 (Or.inl rfl)
  have hno2 := head122_no_bottom_colour (by omega) hY hfail hg27 h0 h1 h2 hl 2 (Or.inr rfl)
  by_cases hi : i=0
  · subst i
    have hj : j=q := by omega
    apply hno2
    apply row3_colour_to_restriction
    exact initial_M_periodic_forced hS hsb3 (by omega) hshape (by simpa only [capOffset] using hstrip)
      hvalid (by omega) [] (by simpa only [blockPower,List.nil_append,List.append_nil,hj] using hword)
      (by omega)
  by_cases hj : j=0
  · subst j
    have hiq : i=q := by omega
    apply hno1
    apply row3_colour_to_restriction
    exact periodic_M_forced hS hsb3 (by omega) hshape (by simpa only [capOffset] using hstrip)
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
  -- (eq:Mforce) gives `X₃ ≥ q`; with Lemma lem:fourth, `X₃ = q` and `z ∉ Y`
  have hf := horizontal_crossing_count hS (by omega : 2≤rowLength n 2) hshape
    (by simpa only [capOffset] using hstrip) hvalid (fun a ha => hsb3 a ((board_rows n a 3).mpr (by omega)))
  have hmissing : (rowLength n 2-4,4)∉Y := by
    intro hz; rw [if_pos hz] at hfourth; omega
  have hrow3 : selectedRow Y 3=q := by
    rw [if_neg hmissing] at hfourth; omega
  have exhaust (a : ℕ) (ha : (a,3)∈Y) : (horizontalWord Y (rowLength n 2))[a+1]?=some .M := by
    exact horizontal_crossing_exhaustion hS (by omega) hshape
      (by simpa only [capOffset] using hstrip) hvalid
      (fun a ha => hsb3 a ((board_rows n a 3).mpr (by omega))) (by omega) a ha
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

#print axioms head122_lower
end Erdos168G1
