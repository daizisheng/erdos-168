import G1.FiniteBase
import G1.RealCutoff

namespace Erdos168G1

theorem real_finite_base (t : ℝ) (hl : 256≤t) (hh : t≤55296) : G1Real t := by
  apply (real_iff_integer t).mpr
  apply finite_base
  · apply (Nat.le_floor_iff (by linarith : 0≤t)).mpr
    exact_mod_cast hl
  · have hf := Nat.floor_le (by linarith : 0≤t)
    have hi : (⌊t⌋₊ : ℝ)≤55296 := hf.trans hh
    exact_mod_cast hi

theorem real_upper (t : ℝ) :
    ∃ Y, IsCover (realBoard t) Y ∧ Y.card=realG t := g_upper ⌊t⌋₊

#print axioms real_finite_base
#print axioms real_upper
end Erdos168G1
