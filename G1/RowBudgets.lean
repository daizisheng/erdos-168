import G1.HorizontalFailure
import G1.ColumnBudgets
import G1.HorizontalWord

namespace Erdos168G1
open Budgets

def rowDelta (n y c : ℕ) : ℤ :=
  (removedRows n y c : ℤ)+gamma (n/3^y) ((c+y)%3)-gamma n c

theorem row_candidate_difference (n y : ℕ) (hy : y=1 ∨ y=2 ∨ y=3 ∨ y=4) :
    (g n : ℤ)-g (n/3^y)=max3 (rowDelta n y 0-slack n 0)
      (rowDelta n y 1-slack n 1) (rowDelta n y 2-slack n 2) := by
  have h0 := candidate_rows_split n y 0 (by decide)
  have h1 := candidate_rows_split n y 1 (by decide)
  have h2 := candidate_rows_split n y 2 (by decide)
  have hs0 := g_le_candidate n 0 (by decide)
  have hs1 := g_le_candidate n 1 (by decide)
  have hs2 := g_le_candidate n 2 (by decide)
  rcases hy with rfl | rfl | rfl | rfl
  all_goals
    unfold rowDelta
    norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod,Nat.reducePow] at h0 h1 h2 ⊢
    unfold slack g max3 at *
    omega

theorem selected_rows_succ (Y : Finset Point) (b : ℕ) :
    (Y.filter (fun p => p.2<b+1)).card=(Y.filter (fun p => p.2<b)).card+selectedRow Y b := by
  have hs := Finset.card_filter_add_card_filter_not (s:=Y.filter (fun p => p.2<b+1)) (fun p => p.2<b)
  have h0 : (Y.filter (fun p => p.2<b+1)).filter (fun p => p.2<b)=Y.filter (fun p => p.2<b) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hy,_⟩,hb⟩; exact ⟨hy,hb⟩
    · rintro ⟨hy,hb⟩; exact ⟨⟨hy,by omega⟩,hb⟩
  have h1 : (Y.filter (fun p => p.2<b+1)).filter (fun p => ¬p.2<b)=Y.filter (fun p => p.2=b) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hy,hb⟩,hb'⟩; exact ⟨hy,by omega⟩
    · rintro ⟨hy,hb⟩; exact ⟨⟨hy,by omega⟩,by omega⟩
  rw [h0,h1] at hs
  exact hs.symm

theorem selected_rows_one (Y : Finset Point) : (Y.filter (fun p => p.2<1)).card=selectedRow Y 0 := by
  unfold selectedRow
  congr 1
  ext p
  simp only [Finset.mem_filter]
  exact and_congr_right (fun _ => by omega)

theorem same_cover_horizontal_budget {n : ℕ} {Y : Finset Point}
    (hY : IsCover (board n) Y) (hcost : Y.card+1=g n)
    (hs : (Y.filter (fun p => p.2<3)).card=rowLength n 2+1)
    (hg1 : G1At (n/3)) (hg2 : G1At (n/9)) :
    HB (rowLength n 2) (selectedRow Y 0) (selectedRow Y 1) (selectedRow Y 2)
      (max3 (rowDelta n 1 0-slack n 0) (rowDelta n 1 1-slack n 1) (rowDelta n 1 2-slack n 2))
      (max3 (rowDelta n 2 0-slack n 0) (rowDelta n 2 1-slack n 1) (rowDelta n 2 2-slack n 2)) := by
  have h1 := lower_from_restriction (x:=0) (y:=1) hY (by simpa using hg1)
  have h2 := lower_from_restriction (x:=0) (y:=2) hY (by simpa using hg2)
  simp only [Nat.pow_zero,Nat.one_mul,Nat.zero_le,true_and,not_le] at h1 h2
  rw [selected_rows_one] at h1
  have hs2 := selected_rows_succ Y 1
  rw [selected_rows_one] at hs2
  have hs3 := selected_rows_succ Y 2
  simp only [Nat.reduceAdd] at hs2 hs3
  have hd1 := row_candidate_difference n 1 (Or.inl rfl)
  have hd2 := row_candidate_difference n 2 (Or.inr (Or.inl rfl))
  norm_num only [Nat.reducePow] at h1 h2 hd1 hd2
  unfold HB
  omega

#print axioms row_candidate_difference
#print axioms same_cover_horizontal_budget
end Erdos168G1
