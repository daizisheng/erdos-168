import G1.FiniteBase
import G1.Head122
import G1.Staircase
import G1.ThreeRows

/-! Modules merged into one file (to cut import overhead): LargeStep, Complete. -/

-- ===== G1.LargeStep =====
section
namespace Erdos168G1

/-- Paper Theorem `thm:step`: the induction step. No extremal choice of the failure is made. -/
theorem g1_large_step (n : ℕ) (hn : 55296<n)
    (ih : ∀ k, 256≤k → k<n → G1At k) : G1At n := by
  have smaller (x y : ℕ) (hp : (x,y)∈inductionCuts) : G1At (n/(2^x*3^y)) := by
    have hr := induction_cut_in_range n hn (x,y) hp
    exact ih _ hr.1 hr.2
  have hg2 : G1At (n/2) := by simpa using smaller 1 0 (by simp [inductionCuts])
  have hg4 : G1At (n/4) := by simpa using smaller 2 0 (by simp [inductionCuts])
  have hg8 : G1At (n/8) := by simpa using smaller 3 0 (by simp [inductionCuts])
  have hg3 : G1At (n/3) := by simpa using smaller 0 1 (by simp [inductionCuts])
  have hg9 : G1At (n/9) := by simpa using smaller 0 2 (by simp [inductionCuts])
  have hg27 : G1At (n/27) := by simpa using smaller 0 3 (by simp [inductionCuts])
  have hg81 : G1At (n/81) := by simpa using smaller 0 4 (by simp [inductionCuts])
  have hg162 : G1At (n/162) := by simpa using smaller 1 4 (by simp [inductionCuts])
  refine ⟨g_upper n,?_⟩
  intro Y hY
  rcases first_three_drops (by omega : 256≤n) with
    ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · exact head121_221_lower (by omega) hY hg27 h1 h2
  · exact head122_lower hn hY h0 h1 h2 hg2 hg4 hg8 hg3 hg9 hg27 hg162
  · exact head212_lower (by omega) hY h0 h1 h2 hg3 hg9 hg27 hg81
  · exact head121_221_lower (by omega) hY hg27 h1 h2

#print axioms g1_large_step
end Erdos168G1
end

-- ===== G1.Complete =====
section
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
end
