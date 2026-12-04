import G1.Thresholds
import Mathlib.Data.Real.Archimedean

namespace Erdos168G1

noncomputable section

/-- The real-cutoff board. Membership below is proved to be exactly
2^a 3^b ≤ t, rather than an approximation to that set. -/
def realBoard (t : ℝ) : Finset Point := board ⌊t⌋₊

theorem mem_realBoard {t : ℝ} (ht : 0≤t) (p : Point) :
    p ∈ realBoard t ↔ (2:ℝ)^p.1*3^p.2≤t := by
  rw [realBoard,mem_board,Nat.le_floor_iff ht]
  simp [weight]

def realGamma (t : ℝ) (c : ℕ) : ℕ := gamma ⌊t⌋₊ c
def realCandidate (t : ℝ) (c : ℕ) : ℕ := (colourPoints (realBoard t) c).card-realGamma t c
def realG (t : ℝ) : ℕ := min (realCandidate t 0) (min (realCandidate t 1) (realCandidate t 2))

def G1Real (t : ℝ) : Prop :=
  (∃ Y, IsCover (realBoard t) Y ∧ Y.card=realG t) ∧
  ∀ Y, IsCover (realBoard t) Y → realG t≤Y.card

theorem real_iff_integer (t : ℝ) : G1Real t ↔ G1At ⌊t⌋₊ := Iff.rfl

/-- This is a transfer interface, NOT a proof of the missing universal integer step. -/
theorem real_from_integer
    (hall : ∀ n, 256≤n → G1At n) : ∀ t : ℝ, 256≤t → G1Real t := by
  intro t ht
  apply (real_iff_integer t).mpr
  apply hall
  apply (Nat.le_floor_iff (by linarith : 0≤t)).mpr
  exact_mod_cast ht

#print axioms mem_realBoard
end
end Erdos168G1
