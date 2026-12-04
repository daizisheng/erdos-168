import G1.RowGeometry

namespace Erdos168G1

theorem g_congr {n k : ℕ} (h : board n = board k) : g n = g k := by
  simp only [g,candidate,gamma,drop,rowLength,h]
  rfl

theorem g1_congr {n k : ℕ} (h : board n = board k) : G1At n ↔ G1At k := by
  simp only [G1At,h,g_congr h]

theorem board_between {lo hi n : ℕ} (hl : lo ≤ n) (hh : n ≤ hi)
    (heq : board lo = board hi) : board n = board lo := by
  apply Finset.Subset.antisymm
  · rw [heq]
    exact board_mono hh
  · exact board_mono hl

def LastCutoff (a : ℕ) : List ℕ → ℕ
  | [] => a
  | b::bs => LastCutoff b bs

def FlatGaps : List ℕ → Prop
  | [] => True
  | [_] => True
  | a::b::bs => board a = board (b-1) ∧ FlatGaps (b::bs)

/-- Converts seed thresholds PLUS checked constant-board gaps into the whole integer interval. -/
theorem fill_threshold_gaps (a : ℕ) (xs : List ℕ)
    (hseed : ∀ k ∈ a::xs, G1At k) (hgap : FlatGaps (a::xs))
    (n : ℕ) (hl : a ≤ n) (hh : n ≤ LastCutoff a xs) : G1At n := by
  induction xs generalizing a with
  | nil =>
    have : n=a := by simp only [LastCutoff] at hh; omega
    subst n
    exact hseed a (by simp)
  | cons b bs ih =>
    by_cases hn : n < b
    · have heq := board_between hl (show n ≤ b-1 by omega) hgap.1
      exact (g1_congr heq).mpr (hseed a (by simp))
    · apply ih b
      · intro k hk
        exact hseed k (List.mem_cons_of_mem _ hk)
      · exact hgap.2
      · omega
      · exact hh

/-- Strong induction interface, keeping the large-cutoff obligation explicit. -/
theorem g1_from_base_and_step
    (base : ∀ n, 256 ≤ n → n ≤ 55296 → G1At n)
    (step : ∀ n, 55296 < n →
      (∀ k, 256 ≤ k → k < n → G1At k) → G1At n) :
    ∀ n, 256 ≤ n → G1At n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hb : n ≤ 55296
    · exact base n hn hb
    · exact step n (by omega) (fun k hk hkn => ih k hkn hk)

#print axioms fill_threshold_gaps
end Erdos168G1
