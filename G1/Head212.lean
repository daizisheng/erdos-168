import G1.ThreeRows
import G1.Words

/-! Modules merged into one file (to cut import overhead): Head212Budget, Head212. -/

-- ===== G1.Head212Budget =====
section
/-! Paper §6.5, Lemma `lem:212budget`: in head 212, a failure has `X₃ ≤ X₂ - 1`.
Only the bounds `Δ_{0,y} ≤ max_c B_c(0,y)` are used; no slack is assumed to vanish. -/

namespace Erdos168G1
open Strip Budgets

/-- `max_c B_c(0,2) ≤ 2q+2+[s=2]` (paper table in Lemma `lem:212budget`). -/
theorem head212_B02_bound {n eps : ℕ}
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (h3 : drop n 3=1+eps) (heps : eps≤1) (c : ℕ) (hc : c<3) :
    rowDelta n 2 c≤2*((rowLength n 2/3 : ℕ) : ℤ)+2+(if rowLength n 2%3=2 then 1 else 0) := by
  obtain ⟨hl0,hl1,_⟩ := head212_lengths h0 h1 h2
  obtain ⟨_,hd⟩ := head212_row_deltas h0 h1 h2 h3 heps c hc
  rw [hd,rowColourCount_formula n 0 c hc,rowColourCount_formula n 1 c hc,hl0,hl1]
  generalize rowLength n 2=t
  obtain rfl | rfl | rfl : c=0 ∨ c=1 ∨ c=2 := by omega
  all_goals norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.reduceAdd,Nat.sub_zero]
  all_goals push_cast
  all_goals split_ifs <;> omega

/-- `max_c (θ₃(c)+γ) ≤ q+[s=2]`, the fourth-row part of `max_c B_c(0,4)`. -/
theorem head212_B04_bound {n eps : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (h3 : drop n 3=1+eps) (heps : eps≤1) (c : ℕ) (hc : c<3) :
    (rowColourCount n 3 c : ℤ)+gamma (n/81) ((c+1)%3)≤
      ((rowLength n 2/3 : ℕ) : ℤ)+(if rowLength n 2%3=2 then 1 else 0) := by
  obtain ⟨_,_,hl3⟩ := head212_lengths h0 h1 h2
  rw [head212_fourth_gamma hn h0 h1 h2 h3 heps c hc,rowColourCount_formula n 3 c hc]
  have hr : rowLength n 3=rowLength n 2-2 := by omega
  have hp : 4≤rowLength n 2 := by
    have hh := (board_rows n 3 2).mp (mem_board.mpr (by norm_num [weight]; omega))
    omega
  rw [hr]
  generalize rowLength n 2=t at hp ⊢
  obtain rfl | rfl | rfl : c=0 ∨ c=1 ∨ c=2 := by omega
  all_goals norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.reduceAdd,Nat.sub_zero]
  all_goals push_cast
  all_goals split_ifs <;> omega

theorem head212_budget {n eps : ℕ} {Y : Finset Point}
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (h3 : drop n 3=1+eps) (heps : eps≤1)
    (hn : 6912≤n)
    (hb : HB (rowLength n 2) (selectedRow Y 0) (selectedRow Y 1) (selectedRow Y 2)
      (max3 (rowDelta n 1 0-slack n 0) (rowDelta n 1 1-slack n 1) (rowDelta n 1 2-slack n 2))
      (max3 (rowDelta n 2 0-slack n 0) (rowDelta n 2 1-slack n 1) (rowDelta n 2 2-slack n 2)))
    (h4 : (selectedRow Y 3 : ℤ)≤
      max3 ((rowColourCount n 3 0 : ℤ)+gamma (n/81) 1-slack n 0)
        ((rowColourCount n 3 1 : ℤ)+gamma (n/81) 2-slack n 1)
        ((rowColourCount n 3 2 : ℤ)+gamma (n/81) 0-slack n 2)-1) :
    selectedRow Y 3+1≤selectedRow Y 2 := by
  have a0 := head212_B02_bound h0 h1 h2 h3 heps 0 (by decide)
  have a1 := head212_B02_bound h0 h1 h2 h3 heps 1 (by decide)
  have a2 := head212_B02_bound h0 h1 h2 h3 heps 2 (by decide)
  have b0 := head212_B04_bound hn h0 h1 h2 h3 heps 0 (by decide)
  have b1 := head212_B04_bound hn h0 h1 h2 h3 heps 1 (by decide)
  have b2 := head212_B04_bound hn h0 h1 h2 h3 heps 2 (by decide)
  norm_num only [Nat.reduceAdd,Nat.reduceMod] at b0 b1 b2
  have s0 : (0:ℤ)≤slack n 0 := Int.natCast_nonneg _
  have s1 : (0:ℤ)≤slack n 1 := Int.natCast_nonneg _
  have s2 : (0:ℤ)≤slack n 2 := Int.natCast_nonneg _
  unfold HB at hb
  have ht : rowLength n 2=3*(rowLength n 2/3)+rowLength n 2%3 := by omega
  unfold max3 at hb h4
  split_ifs at a0 a1 a2 b0 b1 b2 <;> omega

#print axioms head212_budget
end Erdos168G1
end

-- ===== G1.Head212 =====
section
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
end
