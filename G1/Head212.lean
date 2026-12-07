import G1.Head212Budget
import G1.PeriodicWords
import G1.HorizontalPeriodicTrace

namespace Erdos168G1
open Strip Words

/-- Paper Proposition `prop:212`: there is no failure with head `212`. -/
theorem head212_lower {n : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y)
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (hg1 : G1At (n/3)) (hg2 : G1At (n/9))
    (hg3 : G1At (n/27)) (hg4 : G1At (n/81)) : g n≤Y.card := by
  by_contra hbad
  have hfail : Y.card<g n := by omega
  obtain ⟨hcost,_,hstrip,_⟩ := horizontal_failure hn hY hfail hg3
  obtain ⟨hl0,hl1,hl3⟩ := head212_lengths h0 h1 h2
  have hlen : 6≤rowLength n 2 := by
    have hh := (board_rows n 5 2).mp (mem_board.mpr (by norm_num [weight]; omega))
    omega
  have hm : rowLength n 2-1+1=rowLength n 2 := by omega
  -- Y covers the strip board, which is of type A (paper §5, §6.4)
  have hS := strip_cover_at_equality (by omega) hY hstrip
  have hsb3 (a : ℕ) (ha : (a,3)∈board n) : (a,3)∈stripBoard n := (stripBoard_row (by decide)).mpr ha
  have hshape := shape_A212 h0 h1
  have hshape' : HasStripShape (transpose (stripBoard n)) (rowLength n 2-1+1) .A := by
    rwa [hm]
  have heq : (Y.filter (fun p => p.2<3)).card=rowLength n 2-1+2 := by omega
  -- the word and the counts (eq:Xw)
  obtain ⟨u,v,huv,hv,hwlen,hL,hM,hR,_,_,_⟩ :=
    normalized_horizontal hS (rowLength n 2-1) .A (Or.inl rfl) hshape' heq
  simp only [hm] at hv hwlen hL hM hR
  -- crossing count (eq:Mforce) and identity (id3), hence (eq:Mforce2)
  have hf := horizontal_crossing_count hS (by omega : 2≤rowLength n 2) hshape
    (by simpa only [capOffset] using hstrip) hv (fun a ha => hsb3 a ((board_rows n a 3).mpr (by omega)))
  have hne : horizontalWord Y (rowLength n 2)≠[] := by
    intro h; rw [h] at hwlen; simp at hwlen; omega
  have hid := forced_identity _ hv hne
  -- Lemma lem:212budget
  obtain ⟨eps,heps,he3⟩ : ∃ eps : ℕ, eps≤1 ∧ drop n 3=1+eps := by
    rcases head212_tail hn h0 h1 h2 with h | h
    · exact ⟨0,by decide,by omega⟩
    · exact ⟨1,by decide,by omega⟩
  have hbud := head212_budget h0 h1 h2 he3 heps hn
    (same_cover_horizontal_budget hY hcost hstrip hg1 hg2)
    (head212_fourth_row_bound hn hY hcost hstrip hg4 h0 h1 h2)
  -- Lemma lem:212words
  have hML : edges .M .L (horizontalWord Y (rowLength n 2))=0 := by omega
  have hMM : edges .M .M (horizontalWord Y (rowLength n 2))=0 := by omega
  have hfL : first .L (horizontalWord Y (rowLength n 2))=0 := by omega
  have hno1 := head212_no_bottom_colour hn hY hfail hg3 h0 h1 h2 1 (by decide)
  have hno2 := head212_no_bottom_colour hn hY hfail hg3 h0 h1 h2 2 (by decide)
  -- Proposition prop:212, via Lemma lem:periodic
  rcases periodic_words _ hv hML hMM hfL with ⟨q,tail,hw,ht⟩ | ⟨q,tail,hw,ht⟩
  · have hl := congrArg List.length hw
    simp only [List.length_append,blockPower_length] at hl
    apply hno1
    apply row3_colour_to_restriction
    exact periodic_M_forced hS hsb3 (by omega) hshape (by simpa only [capOffset] using hstrip)
      hv (by omega) tail hw (by omega)
  · have hl := congrArg List.length hw
    simp only [List.length_cons,List.length_append,blockPower_length] at hl
    apply hno2
    apply row3_colour_to_restriction
    exact initial_M_periodic_forced hS hsb3 (by omega) hshape (by simpa only [capOffset] using hstrip)
      hv (by omega) tail hw (by omega)

#print axioms head212_lower
end Erdos168G1
