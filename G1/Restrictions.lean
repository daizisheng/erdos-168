import G1.RowGeometry
import Mathlib.Tactic.Ring

namespace Erdos168G1

def shift (x y : ℕ) (p : Point) : Point := (p.1+x,p.2+y)

theorem shift_weight (x y : ℕ) (p : Point) :
    weight (shift x y p) = weight p * (2^x * 3^y) := by
  simp only [weight, shift, Nat.pow_add]
  ring

theorem shift_mem_board (n x y : ℕ) (p : Point) :
    shift x y p ∈ board n ↔ p ∈ board (n / (2^x*3^y)) := by
  rw [mem_board, shift_weight, mem_board,
    Nat.le_div_iff_mul_le (by positivity : 0 < 2^x*3^y)]

def restrictedCover (n : ℕ) (Y : Finset Point) (x y : ℕ) : Finset Point :=
  (board (n / (2^x*3^y))).filter (fun p => shift x y p ∈ Y)

theorem restricted_isCover {n : ℕ} {Y : Finset Point}
    (hY : IsCover (board n) Y) (x y : ℕ) :
    IsCover (board (n / (2^x*3^y))) (restrictedCover n Y x y) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro a b ha he hn
  have ha' := (shift_mem_board n x y (a,b)).mpr ha
  have he' := (shift_mem_board n x y (a+1,b)).mpr he
  have hn' := (shift_mem_board n x y (a,b+1)).mpr hn
  have h := hY.2 (a+x) (b+y) ha'
    (by simpa only [shift, Nat.add_right_comm] using he')
    (by simpa only [shift, Nat.add_right_comm] using hn')
  rcases h with h | h | h
  · exact Or.inl (Finset.mem_filter.mpr ⟨ha,h⟩)
  · right; left
    apply Finset.mem_filter.mpr
    exact ⟨he,by simpa only [shift, Nat.add_right_comm] using h⟩
  · right; right
    apply Finset.mem_filter.mpr
    exact ⟨hn,by simpa only [shift, Nat.add_right_comm] using h⟩

theorem restricted_card {n : ℕ} {Y : Finset Point}
    (hY : Y ⊆ board n) (x y : ℕ) :
    (restrictedCover n Y x y).card =
      (Y.filter (fun p => x ≤ p.1 ∧ y ≤ p.2)).card := by
  apply Finset.card_bij (fun p _ => shift x y p)
  · intro p hp
    have hy := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨hy,by simp only [shift]; omega⟩
  · intro p hp q hq heq
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    apply Prod.ext <;> simp only [shift] at hx hy <;> omega
  · intro p hp
    obtain ⟨hpY,hpx,hpy⟩ := Finset.mem_filter.mp hp
    have hs : shift x y (p.1-x,p.2-y) = p := by
      apply Prod.ext <;> simp only [shift] <;> omega
    refine ⟨(p.1-x,p.2-y), ?_, hs⟩
    apply Finset.mem_filter.mpr
    refine ⟨(shift_mem_board n x y _).mp ?_, ?_⟩
    · rw [hs]; exact hY hpY
    · rw [hs]; exact hpY

theorem cover_split {n : ℕ} {Y : Finset Point}
    (hY : IsCover (board n) Y) (x y : ℕ) :
    (restrictedCover n Y x y).card +
      (Y.filter (fun p => ¬(x ≤ p.1 ∧ y ≤ p.2))).card = Y.card := by
  rw [restricted_card hY.1]
  exact Finset.card_filter_add_card_filter_not _

theorem lower_from_restriction {n x y : ℕ} {Y : Finset Point}
    (hY : IsCover (board n) Y) (hg : G1At (n/(2^x*3^y))) :
    g (n/(2^x*3^y)) + (Y.filter (fun p => ¬(x ≤ p.1 ∧ y ≤ p.2))).card ≤ Y.card := by
  have hl := hg.2 _ (restricted_isCover hY x y)
  have heq := cover_split hY x y
  omega

theorem shifted_colour (x y : ℕ) (p : Point) :
    colour (shift x y p) = (colour p + x + 2*y) % 3 := by
  simp only [colour,shift]
  omega

#print axioms lower_from_restriction
end Erdos168G1
