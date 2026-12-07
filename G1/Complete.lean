import G1.LargeStep
import G1.FiniteBase
import G1.RealCutoff

namespace Erdos168G1

/-- Complete G1 for every integer cutoff, including the kernel-checked finite base. -/
theorem g1_integer (n : ℕ) (hn : 256≤n) : G1At n :=
  g1_from_base_and_step finite_base g1_large_step n hn

/-- Complete G1: the original gamma-corrected minimum cover formula for ALL real t ≥ 256. -/
theorem g1_real (t : ℝ) (ht : 256≤t) : G1Real t :=
  real_from_integer g1_integer t ht

/-- Expanded statement: an optimal cover exists and every original corner cover
has at least the advertised cardinality. No recurrence premise remains. -/
theorem minimum_corner_cover_real (t : ℝ) (ht : 256≤t) :
    (∃ Y, IsCover (realBoard t) Y ∧ Y.card=realG t) ∧
    ∀ Y, IsCover (realBoard t) Y → realG t≤Y.card := g1_real t ht

#check g1_integer
#check g1_real
#check minimum_corner_cover_real
#print axioms g1_integer
#print axioms g1_real
#print axioms minimum_corner_cover_real
end Erdos168G1
