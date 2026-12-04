import G1.Restrictions

namespace Erdos168G1

theorem row_positive {n b : ℕ} (h : 3^b ≤ n) : 0 < rowLength n b := by
  apply (board_rows n 0 b).mp
  apply mem_board.mpr
  simpa [weight] using h

theorem last_in_row {n b : ℕ} (h : 0 < rowLength n b) :
    2^(rowLength n b-1)*3^b ≤ n := by
  change weight (rowLength n b-1,b) ≤ n
  apply mem_board.mp
  apply (board_rows n _ _).mpr
  omega

theorem first_out_of_row (n b : ℕ) : n < 2^(rowLength n b)*3^b := by
  apply Nat.lt_of_not_ge
  intro h
  have hm : (rowLength n b,b) ∈ board n := mem_board.mpr h
  have := (board_rows n _ _).mp hm
  omega

/-- Floor/ceiling row-drop estimate, proved with integer powers, not logarithmic approximations. -/
theorem row_gap {n b j k : ℕ} (hn : 3^(b+j) ≤ n)
    (hlo : 2^k ≤ 3^j) (hhi : 3^j < 2^(k+1)) :
    rowLength n (b+j)+k ≤ rowLength n b ∧
      rowLength n b ≤ rowLength n (b+j)+k+1 := by
  have hpos := row_positive hn
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hl := last_in_row hpos
  have hu := first_out_of_row n (b+j)
  rw [hr] at hl hu ⊢
  simp only [Nat.succ_sub_one] at hl
  have hlow : 2^(r+k)*3^b ≤ n := by
    calc
      2^(r+k)*3^b = (2^r*3^b)*2^k := by rw [Nat.pow_add]; ring
      _ ≤ (2^r*3^b)*3^j := Nat.mul_le_mul_left _ hlo
      _ = 2^r*3^(b+j) := by rw [Nat.pow_add]; ring
      _ ≤ n := hl
  have hmem := (board_rows n (r+k) b).mp (mem_board.mpr hlow)
  have hhigh : n < 2^(r+1+k+1)*3^b := by
    calc
      n < 2^(r+1)*3^(b+j) := hu
      _ = (2^(r+1)*3^b)*3^j := by rw [Nat.pow_add]; ring
      _ < (2^(r+1)*3^b)*2^(k+1) :=
        Nat.mul_lt_mul_of_pos_left hhi (by positivity)
      _ = 2^(r+1+k+1)*3^b := by rw [show r+1+k+1=(r+1)+(k+1) by omega, Nat.pow_add]; ring
  have hnmem : ¬ (r+1+k+1,b) ∈ board n := by
    intro hp
    have := mem_board.mp hp
    change 2^(r+1+k+1)*3^b ≤ n at this
    omega
  have hh : ¬ r+1+k+1 < rowLength n b := fun h => hnmem ((board_rows n _ _).mpr h)
  omega

theorem first_three_drops {n : ℕ} (hn : 256 ≤ n) :
    (drop n 0=1 ∧ drop n 1=2 ∧ drop n 2=1) ∨
    (drop n 0=1 ∧ drop n 1=2 ∧ drop n 2=2) ∨
    (drop n 0=2 ∧ drop n 1=1 ∧ drop n 2=2) ∨
    (drop n 0=2 ∧ drop n 1=2 ∧ drop n 2=1) := by
  have h01 := row_gap (n:=n) (b:=0) (j:=1) (k:=1) (by norm_num; omega) (by decide) (by decide)
  have h12 := row_gap (n:=n) (b:=1) (j:=1) (k:=1) (by norm_num; omega) (by decide) (by decide)
  have h23 := row_gap (n:=n) (b:=2) (j:=1) (k:=1) (by norm_num; omega) (by decide) (by decide)
  have h02 := row_gap (n:=n) (b:=0) (j:=2) (k:=3) (by norm_num; omega) (by decide) (by decide)
  have h13 := row_gap (n:=n) (b:=1) (j:=2) (k:=3) (by norm_num; omega) (by decide) (by decide)
  have h03 := row_gap (n:=n) (b:=0) (j:=3) (k:=4) (by norm_num; omega) (by decide) (by decide)
  simp only [Nat.reduceAdd] at h01 h12 h23 h02 h13 h03
  unfold drop
  simp only [Nat.reduceAdd]
  omega

#print axioms row_gap
#print axioms first_three_drops
end Erdos168G1
