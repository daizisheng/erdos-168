import G1.ActualVertical
import G1.InductionRanges

namespace Erdos168G1
open Budgets

def slack (n c : ℕ) : ℕ := candidate n c-g n
def selectedColumn (Y : Finset Point) (a : ℕ) : ℕ := (Y.filter (fun p => p.1=a)).card

theorem g_le_candidate (n c : ℕ) (hc : c<3) : g n≤candidate n c := by
  obtain rfl | rfl | rfl : c=0 ∨ c=1 ∨ c=2 := by omega
  all_goals unfold g; omega

theorem column_candidate_difference (n x : ℕ) (hn : 55296<n) (hx : x=1 ∨ x=2 ∨ x=3) :
    (g n : ℤ)-g (n/2^x)=max3
      ((removedColumns n x 0 : ℤ)-slack n 0)
      ((removedColumns n x 1 : ℤ)-slack n 1)
      ((removedColumns n x 2 : ℤ)-slack n 2) := by
  have hrow : 3<rowLength n 0 := by
    exact (board_rows n 3 0).mp (mem_board.mpr (by norm_num [weight]; omega))
  have hrow3 : 3≤rowLength n 3 := by
    have hh := (board_rows n 2 3).mp (mem_board.mpr (by norm_num [weight]; omega))
    omega
  have he (c : ℕ) (hc : c<3) := candidate_columns_split n x c hc (by omega) (by omega)
    (gamma_le_colour (n/2^x) c)
  have h0 := he 0 (by decide)
  have h1 := he 1 (by decide)
  have h2 := he 2 (by decide)
  have hs0 := g_le_candidate n 0 (by decide)
  have hs1 := g_le_candidate n 1 (by decide)
  have hs2 := g_le_candidate n 2 (by decide)
  rcases hx with rfl | rfl | rfl <;> norm_num at h0 h1 h2 ⊢ <;>
    unfold slack g max3 at * <;> omega

theorem selected_two_columns (Y : Finset Point) :
    (Y.filter (fun p => p.1<2)).card=selectedColumn Y 0+selectedColumn Y 1 := by
  have hs := Finset.card_filter_add_card_filter_not (s:=Y.filter (fun p => p.1<2)) (fun p => p.1=0)
  have h0 : (Y.filter (fun p => p.1<2)).filter (fun p => p.1=0)=Y.filter (fun p => p.1=0) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hy,_⟩,hz⟩; exact ⟨hy,hz⟩
    · rintro ⟨hy,hz⟩; exact ⟨⟨hy,by omega⟩,hz⟩
  have h1 : (Y.filter (fun p => p.1<2)).filter (fun p => ¬ p.1=0)=Y.filter (fun p => p.1=1) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hy,hx⟩,hz⟩; exact ⟨hy,by omega⟩
    · rintro ⟨hy,hz⟩; exact ⟨⟨hy,by omega⟩,by omega⟩
  rw [h0,h1] at hs
  exact hs.symm

theorem same_cover_column_budgets {n k : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y) (hcost : Y.card+1=g n)
    (hs : (Y.filter (fun p => p.1<3)).card=k)
    (hg1 : G1At (n/2)) (hg2 : G1At (n/4)) :
    (selectedColumn Y 0 : ℤ)≤(g n : ℤ)-g (n/2)-1 ∧
    (k : ℤ)-((g n : ℤ)-g (n/4))+1≤selectedColumn Y 2 := by
  have h1 := lower_from_restriction (x:=1) (y:=0) hY (by simpa using hg1)
  have h2 := lower_from_restriction (x:=2) (y:=0) hY (by simpa using hg2)
  simp only [Nat.pow_zero,Nat.mul_one,Nat.zero_le,and_true,not_le] at h1 h2
  have he1 : (Y.filter (fun p => p.1<1)).card=selectedColumn Y 0 := by
    unfold selectedColumn
    congr 1
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => by omega)
  have he2 : (Y.filter (fun p => p.1<3)).card=
      (Y.filter (fun p => p.1<2)).card+selectedColumn Y 2 := by
    have hh := Finset.card_filter_add_card_filter_not (s:=Y.filter (fun p => p.1<3)) (fun p => p.1<2)
    have hh1 : (Y.filter (fun p => p.1<3)).filter (fun p => p.1<2)=Y.filter (fun p => p.1<2) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hy,_⟩,hz⟩; exact ⟨hy,hz⟩
      · rintro ⟨hy,hz⟩; exact ⟨⟨hy,by omega⟩,hz⟩
    have hh2 : (Y.filter (fun p => p.1<3)).filter (fun p => ¬ p.1<2)=Y.filter (fun p => p.1=2) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hy,hx⟩,hz⟩; exact ⟨hy,by omega⟩
      · rintro ⟨hy,hz⟩; exact ⟨⟨hy,by omega⟩,by omega⟩
    rw [hh1,hh2] at hh
    exact hh.symm
  rw [he1] at h1
  norm_num at h1 h2
  omega

#print axioms column_candidate_difference
#print axioms same_cover_column_budgets
end Erdos168G1
