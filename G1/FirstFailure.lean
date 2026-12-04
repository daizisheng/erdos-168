import G1.Restrictions
import G1.BudgetTables

namespace Erdos168G1

/-- Exact same-cover extraction. The strip bound and candidate increment
are explicit inputs; neither is hidden inside the induction hypothesis. -/
theorem first_failure_split {n x y k : ℕ} {Y : Finset Point}
    (hY : IsCover (board n) Y) (hfail : Y.card < g n)
    (hg : G1At (n/(2^x*3^y)))
    (hstrip : k ≤ (Y.filter (fun p => ¬(x≤p.1 ∧ y≤p.2))).card)
    (hinc : g n ≤ g (n/(2^x*3^y))+k+1) :
    Y.card+1=g n ∧
      (restrictedCover n Y x y).card=g (n/(2^x*3^y)) ∧
      (Y.filter (fun p => ¬(x≤p.1 ∧ y≤p.2))).card=k ∧
      g n=g (n/(2^x*3^y))+k+1 := by
  have hr := hg.2 _ (restricted_isCover hY x y)
  have hs := cover_split hY x y
  omega

theorem no_failure_of_exact_strip {n x y k : ℕ} {Y : Finset Point}
    (hY : IsCover (board n) Y)
    (hg : G1At (n/(2^x*3^y)))
    (hstrip : k ≤ (Y.filter (fun p => ¬(x≤p.1 ∧ y≤p.2))).card)
    (hinc : g n ≤ g (n/(2^x*3^y))+k) : g n ≤ Y.card := by
  have hr := hg.2 _ (restricted_isCover hY x y)
  have hs := cover_split hY x y
  omega

namespace Budgets
def min3 (a b c : ℤ) : ℤ := min a (min b c)

theorem min3_cases (a b c : ℤ) : min3 a b c=a ∨ min3 a b c=b ∨ min3 a b c=c := by
  unfold min3
  by_cases ha : a≤min b c
  · exact Or.inl (min_eq_left ha)
  · rw [min_eq_right (by omega : min b c≤a)]
    by_cases hb : b≤c
    · exact Or.inr (Or.inl (min_eq_left hb))
    · exact Or.inr (Or.inr (min_eq_right (by omega)))

theorem min3_le (a b c : ℤ) : min3 a b c≤a ∧ min3 a b c≤b ∧ min3 a b c≤c := by
  unfold min3
  exact ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

/-- Exact min/max identity behind every shared candidate-difference budget. -/
theorem candidate_difference (a b c u v w : ℤ) :
    min3 a b c-min3 (a-u) (b-v) (c-w) =
      max3 (u-(a-min3 a b c)) (v-(b-min3 a b c)) (w-(c-min3 a b c)) := by
  unfold max3 min3
  omega

end Budgets
#print axioms first_failure_split
#print axioms Budgets.candidate_difference
end Erdos168G1
