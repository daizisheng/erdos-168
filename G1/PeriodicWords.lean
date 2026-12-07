import G1.BlockGrammar

/-! Paper §5, identity (id3), and §6, Lemma `lem:212words`: a valid word without the
factors `ML`, `MM` and without an initial `L` runs through the cycle `R → L → M → R`. -/

namespace Erdos168G1.Words
open Letter

theorem count_nonempty_last (w : List Letter) (h : w ≠ []) :
    last L w + last M w + last R w = 1 := by
  induction w with
  | nil => exact absurd rfl h
  | cons a ws ih =>
    cases ws with
    | nil => cases a <;> decide
    | cons b bs => exact ih (by simp)

/-- Paper (id3): the sum of (id1) and (id2). -/
theorem forced_identity (w : List Letter) (h : Valid w) (hne : w ≠ []) :
    count M w + 1 = count R w + edges M L w + edges M M w + first L w +
      first M w + last M w := by
  have h1 := lr_identity w h
  have h2 := lm_identity w h
  have h3 := count_nonempty_last w hne
  omega

/-- A word starting with `R` (or empty) without `ML`, `MM` is `(RLM)^q` followed by a
tail of length at most two. -/
theorem periodic_from_R (w : List Letter) (hv : Valid w)
    (hML : edges M L w = 0) (hMM : edges M M w = 0) (hstart : first L w = 0 ∧ first M w = 0) :
    ∃ q tail, w = blockPower q ++ tail ∧ tail.length ≤ 2 := by
  match w, hv, hML, hMM, hstart with
  | [], _, _, _, _ => exact ⟨0, [], rfl, by simp⟩
  | L :: _, _, _, _, hs => simp [first] at hs
  | M :: _, _, _, _, hs => simp [first] at hs
  | [R], _, _, _, _ => exact ⟨0, [R], rfl, by simp⟩
  | R :: L :: [], _, _, _, _ => exact ⟨0, [R, L], rfl, by simp⟩
  | R :: M :: _, hv, _, _, _ => simp [Valid, Step] at hv
  | R :: R :: _, hv, _, _, _ => simp [Valid, Step] at hv
  | R :: L :: L :: _, hv, _, _, _ => simp [Valid, Step] at hv
  | R :: L :: R :: _, hv, _, _, _ => simp [Valid, Step] at hv
  | R :: L :: M :: [], _, _, _, _ => exact ⟨1, [], rfl, by simp⟩
  | R :: L :: M :: L :: _, _, hML, _, _ => simp [edges] at hML
  | R :: L :: M :: M :: _, _, _, hMM, _ => simp [edges] at hMM
  | R :: L :: M :: R :: ws, hv, hML, hMM, _ =>
    have hv' : Valid (R :: ws) := hv.2.2.2
    have hML' : edges M L (R :: ws) = 0 := by simpa [edges] using hML
    have hMM' : edges M M (R :: ws) = 0 := by simpa [edges] using hMM
    obtain ⟨q, tail, hw, ht⟩ := periodic_from_R (R :: ws) hv' hML' hMM' (by simp [first])
    exact ⟨q + 1, tail, by simp [blockPower, hw], ht⟩
termination_by w.length

/-- Paper Lemma `lem:212words`. -/
theorem periodic_words (w : List Letter) (hv : Valid w)
    (hML : edges M L w = 0) (hMM : edges M M w = 0) (hL : first L w = 0) :
    (∃ q tail, w = blockPower q ++ tail ∧ tail.length ≤ 2) ∨
      (∃ q tail, w = M :: (blockPower q ++ tail) ∧ tail.length ≤ 2) := by
  match w, hv, hML, hMM, hL with
  | [], hv, hML, hMM, _ => exact Or.inl (periodic_from_R [] hv hML hMM (by simp [first]))
  | L :: _, _, _, _, hL => simp [first] at hL
  | R :: ws, hv, hML, hMM, _ =>
    exact Or.inl (periodic_from_R (R :: ws) hv hML hMM (by simp [first]))
  | [M], _, _, _, _ => exact Or.inr ⟨0, [], rfl, by simp⟩
  | M :: L :: _, _, hML, _, _ => simp [edges] at hML
  | M :: M :: _, _, _, hMM, _ => simp [edges] at hMM
  | M :: R :: ws, hv, hML, hMM, _ =>
    have hv' : Valid (R :: ws) := hv.2
    have hML' : edges M L (R :: ws) = 0 := by simpa [edges] using hML
    have hMM' : edges M M (R :: ws) = 0 := by simpa [edges] using hMM
    obtain ⟨q, tail, hw, ht⟩ := periodic_from_R (R :: ws) hv' hML' hMM' (by simp [first])
    exact Or.inr ⟨q, tail, by simp [hw], ht⟩

#print axioms forced_identity
#print axioms periodic_words
end Erdos168G1.Words
