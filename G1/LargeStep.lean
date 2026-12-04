import G1.Head122
import G1.LosslessRecurrence

namespace Erdos168G1

/-- The universal induction step. Every recursive premise is a proper original board. -/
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
  obtain ⟨Z,hZ⟩ := exists_max_colour_minimum (board n)
  have hz : g n≤Z.card := by
    rcases first_three_drops (by omega : 256≤n) with
      ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
    · exact head121_221_lower (by omega) hZ.1.1 hg27 h1 h2
    · exact head122_lower_max_min hn hZ h0 h1 h2 hg2 hg4 hg8 hg3 hg9 hg27 hg162
    · exact head212_lower hn hZ.1.1 h0 h1 h2 hg2 hg4 hg8 hg3 hg9 hg27 hg81
    · exact head121_221_lower (by omega) hZ.1.1 hg27 h1 h2
  exact hz.trans (hZ.1.2 Y hY)

#print axioms g1_large_step
end Erdos168G1
