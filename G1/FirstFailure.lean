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
end Budgets
#print axioms first_failure_split
end Erdos168G1
