import G1.HorizontalBudgetApplication
import G1.HorizontalCrossings

namespace Erdos168G1
open Budgets

theorem removedRows_succ (n y c : ℕ) :
    removedRows n (y+1) c=removedRows n y c+rowColourCount n y c := by
  rw [removedRows_sum,Finset.sum_range_succ,←removedRows_sum]

theorem head212_removed_three {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (c : ℕ) (hc : c<3) : removedRows n 3 c=rowLength n 2+1+gamma n c := by
  have hr := raw_three_rows n c hc
  have he := horizontal_212_raw hn h0 h1 h2 c hc
  have hg := gamma_le_colour (n/27) c
  rw [←removedRows_three] at hr
  unfold candidate at hr he
  omega

theorem head212_fourth_delta {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (c : ℕ) (hc : c<3) :
    rowDelta n 4 c=(rowLength n 2+1 : ℕ)+rowColourCount n 3 c+
      gamma (n/81) ((c+1)%3) := by
  unfold rowDelta
  rw [show 4=3+1 from rfl,removedRows_succ,head212_removed_three hn h0 h1 h2 c hc]
  have hm : (c+(3+1))%3=(c+1)%3 := by omega
  rw [hm]
  norm_num only [Nat.reducePow]
  omega

theorem head212_fourth_row_bound {n : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hcost : Y.card+1=g n)
    (hs : (Y.filter (fun p => p.2<3)).card=rowLength n 2+1)
    (hg : G1At (n/81))
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2) :
    (selectedRow Y 3 : ℤ)≤
      max3 ((rowColourCount n 3 0 : ℤ)+gamma (n/81) 1-slack n 0)
        ((rowColourCount n 3 1 : ℤ)+gamma (n/81) 2-slack n 1)
        ((rowColourCount n 3 2 : ℤ)+gamma (n/81) 0-slack n 2)-1 := by
  have hr := lower_from_restriction (x:=0) (y:=4) hY (by simpa using hg)
  simp only [Nat.pow_zero,Nat.one_mul,Nat.zero_le,true_and,not_le,show 3^4=81 from rfl] at hr
  have hsplit := selected_rows_succ Y 3
  rw [hs] at hsplit
  have he := row_candidate_difference n 4 (Or.inr (Or.inr (Or.inr rfl)))
  rw [head212_fourth_delta hn h0 h1 h2 0 (by decide),
    head212_fourth_delta hn h0 h1 h2 1 (by decide),
    head212_fourth_delta hn h0 h1 h2 2 (by decide)] at he
  norm_num only [Nat.reduceAdd,Nat.reduceMod,Nat.reducePow,Nat.cast_add,Nat.cast_one] at he hsplit
  unfold max3 at he ⊢
  omega

theorem head212_fourth_gamma {n eps : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (h3 : drop n 3=1+eps) (heps : eps≤1) (c : ℕ) (hc : c<3) :
    gamma (n/81) ((c+1)%3)=
      if eps=0 ∧ c=(rowLength n 2+1)%3 then 1 else 0 := by
  obtain ⟨hl0,hl1,hl2⟩ := head212_lengths h0 h1 h2
  have h34 := rowLength_mono n (b:=3) (c:=4) (by omega)
  have hp : 4≤rowLength n 2 := by
    have hh := (board_rows n 3 2).mp (mem_board.mpr (by norm_num [weight]; omega))
    omega
  have hg := gamma_row_cut n 4 ((c+1)%3)
  rcases head212_tail hn h0 h1 h2 with ⟨h31,h42⟩ | ⟨h32,h41,h52,h61⟩
  · have he : eps=0 := by omega
    have hl4 : rowLength n 4+3=rowLength n 2 := by
      unfold drop at h31
      simp only [Nat.reduceAdd] at h31
      omega
    simp only [show 3^4=81 from rfl,h42,ite_true] at hg
    rw [hg,he]
    norm_num only
    simp only [true_and]
    split_ifs <;> omega
  · have he : eps=1 := by omega
    simp only [show 3^4=81 from rfl,Nat.reduceAdd,h41,h52,h61] at hg
    rw [hg,he]
    norm_num

theorem head212_fourth_residue_bounds {n eps : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hcost : Y.card+1=g n)
    (hs : (Y.filter (fun p => p.2<3)).card=rowLength n 2+1)
    (hg : G1At (n/81)) (hs0 : slack n 0=0)
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (h3 : drop n 3=1+eps) (heps : eps≤1) :
    (rowLength n 2%3=0 → selectedRow Y 3+1≤rowLength n 2/3) ∧
    (rowLength n 2%3=2 → selectedRow Y 3+eps≤rowLength n 2/3) := by
  have hb := head212_fourth_row_bound hn hY hcost hs hg h0 h1 h2
  have ht0 := head212_fourth_gamma hn h0 h1 h2 h3 heps 0 (by decide)
  have ht1 := head212_fourth_gamma hn h0 h1 h2 h3 heps 1 (by decide)
  have ht2 := head212_fourth_gamma hn h0 h1 h2 h3 heps 2 (by decide)
  norm_num only [Nat.reduceAdd,Nat.reduceMod] at ht0 ht1 ht2
  rw [ht0,ht1,ht2,hs0] at hb
  obtain ⟨_,_,hl⟩ := head212_lengths h0 h1 h2
  rw [rowColourCount_formula n 3 0 (by decide),rowColourCount_formula n 3 1 (by decide),
    rowColourCount_formula n 3 2 (by decide)] at hb
  norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.reduceAdd,Nat.sub_zero] at hb
  generalize ht : rowLength n 2=t at hb hl ⊢
  generalize hr : rowLength n 3=r at hb hl
  generalize hd1 : slack n 1=d1 at hb
  generalize hd2 : slack n 2=d2 at hb
  generalize hX : selectedRow Y 3=X at hb ⊢
  clear hn hY hcost hs hg hs0 h0 h1 h2 h3 ht0 ht1 ht2 ht hr hd1 hd2 hX
  constructor
  · intro hm
    have hp : 1≤t/3 := by clear hb; omega
    have hdiv0 : (r+2)/3=t/3 := by clear hb; omega
    have hdiv1 : (r+2-1)/3=t/3-1 := by clear hb; omega
    have hdiv2 : (r+2-2)/3=t/3-1 := by clear hb; omega
    have hmod : (t+1)%3=1 := by clear hb; omega
    rw [hdiv0,hdiv1,hdiv2,hmod] at hb
    obtain rfl | rfl : eps=0 ∨ eps=1 := by clear hb; omega
    all_goals norm_num only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one] at hb
    all_goals simp only [true_and,false_and,and_true,and_false,ite_true,ite_false,sub_zero] at hb
    all_goals unfold max3 at hb
    all_goals omega
  · intro hm
    have hdiv0 : (r+2)/3=t/3 := by clear hb; omega
    have hdiv1 : (r+2-1)/3=t/3 := by clear hb; omega
    have hdiv2 : (r+2-2)/3=t/3 := by clear hb; omega
    have hmod : (t+1)%3=0 := by clear hb; omega
    rw [hdiv0,hdiv1,hdiv2,hmod] at hb
    obtain rfl | rfl : eps=0 ∨ eps=1 := by clear hb; omega
    all_goals norm_num only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one] at hb
    all_goals simp only [true_and,false_and,and_true,and_false,ite_true,ite_false,sub_zero] at hb
    all_goals unfold max3 at hb
    all_goals omega

#print axioms head212_fourth_residue_bounds
end Erdos168G1
