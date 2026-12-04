import G1.BottomColour
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The ORIGINAL UP-corner board. Integer cutoffs suffice because all
point weights are integers; the real-cutoff bridge is a separate module. -/
namespace Erdos168G1

def weight (p : Point) : ℕ := 2 ^ p.1 * 3 ^ p.2

def board (n : ℕ) : Finset Point :=
  ((Finset.range (Nat.log 2 n + 1)).product
    (Finset.range (Nat.log 3 n + 1))).filter (fun p => weight p ≤ n)

@[simp] theorem mem_board {n : ℕ} {p : Point} :
    p ∈ board n ↔ weight p ≤ n := by
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).2
  · intro hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hp⟩
    · apply Finset.mem_range.mpr
      have h : 2 ^ p.1 ≤ n :=
        le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hp
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) h)
    · apply Finset.mem_range.mpr
      have h : 3 ^ p.2 ≤ n :=
        le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hp
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) h)

theorem board_lower_pairs (n : ℕ) : HasLowerPairs (board n) := by
  intro p hp hb
  obtain ⟨a, b⟩ := p
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  simp only [mem_board, weight, Nat.pow_succ, Nat.succ_eq_add_one,
    Nat.add_sub_cancel] at hp ⊢
  constructor <;> nlinarith [Nat.zero_le (2^a * 3^b)]

theorem board_mono {n n' : ℕ} (h : n ≤ n') : board n ⊆ board n' := by
  intro p hp
  exact mem_board.mpr ((mem_board.mp hp).trans h)

theorem original_bottom_colour_budget (n : ℕ) {Y : Finset Point}
    (hc : IsCover (board n) Y) (c : ℕ) :
    (colourPoints (board n) c).card -
      (missedBottom (board n) Y c).card ≤ Y.card :=
  bottom_colour_budget (board_lower_pairs n) hc c

theorem original_whole_bottom_colour_budget (n : ℕ) {Y : Finset Point}
    (hc : IsCover (board n) Y) (c : ℕ)
    (hb : ∀ p ∈ board n, p.2 = 0 → colour p = c → p ∈ Y) :
    (colourPoints (board n) c).card ≤ Y.card :=
  whole_bottom_colour_budget (board_lower_pairs n) hc c hb

theorem colour_cover (D : Finset Point) (c : ℕ) (hc : c < 3) :
    IsCover D (colourPoints D c) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro a b ha he hn
  have h : colour (a,b) = c ∨ colour (a+1,b) = c ∨ colour (a,b+1) = c := by
    simp only [colour]
    omega
  rcases h with h | h | h
  · exact Or.inl (Finset.mem_filter.mpr ⟨ha, h⟩)
  · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨he, h⟩))
  · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hn, h⟩))

def rowLength (n b : ℕ) : ℕ := ((board n).filter (fun p => p.2 = b)).card
def drop (n b : ℕ) : ℕ := rowLength n b - rowLength n (b+1)

/-- Exactly the correction in the frozen G1 statement, not an optimized DP value. -/
def gamma (n c : ℕ) : ℕ :=
  if drop n 0 = 2 then
    if c = (rowLength n 0 - 1) % 3 then 1 else 0
  else if drop n 0 = 1 ∧ drop n 1 = 2 ∧ drop n 2 = 2 then
    if c = rowLength n 0 % 3 then 1 else 0
  else 0

def candidate (n c : ℕ) : ℕ := (colourPoints (board n) c).card - gamma n c
def g (n : ℕ) : ℕ := min (candidate n 0) (min (candidate n 1) (candidate n 2))

/-- Equality to the ORIGINAL cover number, written without a noncomputable minimizer. -/
def G1At (n : ℕ) : Prop :=
  (∃ Y, IsCover (board n) Y ∧ Y.card = g n) ∧
  ∀ Y, IsCover (board n) Y → g n ≤ Y.card

#print axioms original_bottom_colour_budget
#print axioms original_whole_bottom_colour_budget
#print axioms colour_cover
end Erdos168G1
