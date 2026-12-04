import G1.ShiftGeometry
import Mathlib.Tactic.IntervalCases

namespace Erdos168G1

def gapFloor : ℕ → ℕ
  | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 6 | 5 => 7 | _ => 0

theorem small_row_gap {n : ℕ} (hn : 6912≤n) (b j : ℕ)
    (hj : 1≤j ∧ j≤5) (hb : b+j≤8) :
    rowLength n (b+j)+gapFloor j≤rowLength n b ∧
    rowLength n b≤rowLength n (b+j)+gapFloor j+1 := by
  have hp : 3^(b+j)≤n := by
    have hh := Nat.pow_le_pow_right (by decide : 1≤3) hb
    norm_num at hh
    omega
  obtain ⟨hj0,hj1⟩ := hj
  interval_cases j <;> apply row_gap hp <;> decide

theorem head122_tail {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2) :
    drop n 3=1 ∧ drop n 4=2 ∧ drop n 5=1 := by
  have h01 := small_row_gap hn 0 1 (by omega) (by omega)
  have h12 := small_row_gap hn 1 1 (by omega) (by omega)
  have h23 := small_row_gap hn 2 1 (by omega) (by omega)
  have h34 := small_row_gap hn 3 1 (by omega) (by omega)
  have h45 := small_row_gap hn 4 1 (by omega) (by omega)
  have h56 := small_row_gap hn 5 1 (by omega) (by omega)
  have h14 := small_row_gap hn 1 3 (by omega) (by omega)
  have h35 := small_row_gap hn 3 2 (by omega) (by omega)
  have h16 := small_row_gap hn 1 5 (by omega) (by omega)
  unfold drop at *
  simp only [Nat.reduceAdd,gapFloor] at *
  omega

theorem head121_221_tail {n : ℕ} (hn : 6912≤n)
    (h1 : drop n 1=2) (h2 : drop n 2=1) : drop n 3=2 := by
  have h23 := small_row_gap hn 2 1 (by omega) (by omega)
  have h34 := small_row_gap hn 3 1 (by omega) (by omega)
  have h24 := small_row_gap hn 2 2 (by omega) (by omega)
  unfold drop at *
  simp only [Nat.reduceAdd,gapFloor] at *
  omega

theorem head212_tail {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2) :
    (drop n 3=1 ∧ drop n 4=2) ∨
    (drop n 3=2 ∧ drop n 4=1 ∧ drop n 5=2 ∧ drop n 6=1) := by
  have h23 := small_row_gap hn 2 1 (by omega) (by omega)
  have h34 := small_row_gap hn 3 1 (by omega) (by omega)
  have h45 := small_row_gap hn 4 1 (by omega) (by omega)
  have h56 := small_row_gap hn 5 1 (by omega) (by omega)
  have h67 := small_row_gap hn 6 1 (by omega) (by omega)
  have h35 := small_row_gap hn 3 2 (by omega) (by omega)
  have h25 := small_row_gap hn 2 3 (by omega) (by omega)
  have h46 := small_row_gap hn 4 2 (by omega) (by omega)
  have h27 := small_row_gap hn 2 5 (by omega) (by omega)
  unfold drop at *
  simp only [Nat.reduceAdd,gapFloor] at *
  omega

theorem gamma_row_cut (n y c : ℕ) :
    gamma (n/3^y) c =
      if drop n y=2 then if c=(rowLength n y-1)%3 then 1 else 0
      else if drop n y=1 ∧ drop n (y+1)=2 ∧ drop n (y+2)=2 then
        if c=rowLength n y%3 then 1 else 0
      else 0 := by
  have hd0 := drop_cut n 0 y 0 (by omega)
  have hd1 := drop_cut n 0 y 1 (by omega)
  have hd2 := drop_cut n 0 y 2 (by omega)
  have hl := rowLength_cut n 0 y 0
  simp only [Nat.pow_zero,Nat.one_mul,Nat.zero_add,Nat.sub_zero] at hd0 hd1 hd2 hl
  simp only [gamma,hd0,hd1,hd2,hl,Nat.add_comm]

#print axioms head122_tail
#print axioms head212_tail
end Erdos168G1
