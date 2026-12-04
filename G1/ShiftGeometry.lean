import G1.RowDrops
import G1.ColourCounts

namespace Erdos168G1

theorem rowLength_mono (n : ℕ) {b c : ℕ} (hbc : b≤c) : rowLength n c≤rowLength n b := by
  by_contra hh
  have hm := (board_rows n (rowLength n b) c).mpr (by omega)
  have hw := mem_board.mp hm
  have hp : 3^b≤3^c := Nat.pow_le_pow_right (by decide) hbc
  have hb : (rowLength n b,b)∈board n := by
    apply mem_board.mpr
    exact (Nat.mul_le_mul_left _ hp).trans hw
  have hc := (board_rows n _ _).mp hb
  omega

theorem rowLength_cut (n x y b : ℕ) :
    rowLength (n/(2^x*3^y)) b = rowLength n (b+y)-x := by
  have he (a : ℕ) : a<rowLength (n/(2^x*3^y)) b ↔ a+x<rowLength n (b+y) := by
    rw [← board_rows,← board_rows]
    exact (shift_mem_board n x y (a,b)).symm
  have h1 := he (rowLength (n/(2^x*3^y)) b)
  have h2 := he (rowLength n (b+y)-x)
  omega

theorem drop_cut (n x y b : ℕ) (hx : x≤rowLength n (b+y+1)) :
    drop (n/(2^x*3^y)) b = drop n (b+y) := by
  have hm := rowLength_mono n (b:=b+y) (c:=b+y+1) (by omega)
  simp only [drop,rowLength_cut]
  have he : b+1+y=b+y+1 := by omega
  rw [he]
  omega

theorem rowLength_div_two (n x b : ℕ) :
    rowLength (n/2^x) b = rowLength n b-x := by
  simpa using rowLength_cut n x 0 b

theorem drop_div_two (n x b : ℕ) (hx : x≤rowLength n (b+1)) :
    drop (n/2^x) b = drop n b := by
  simpa using drop_cut n x 0 b (by simpa using hx)

theorem gamma_column_shift (n x c : ℕ) (hc : c<3)
    (hx : x≤rowLength n 3) (hrow : x<rowLength n 0) :
    gamma (n/2^x) c = gamma n ((c+x)%3) := by
  have hd0 := drop_div_two n x 0 (hx.trans (rowLength_mono n (by decide : 1≤3)))
  have hd1 := drop_div_two n x 1 (hx.trans (rowLength_mono n (by decide : 2≤3)))
  have hd2 := drop_div_two n x 2 hx
  simp only [gamma,hd0,hd1,hd2,rowLength_div_two]
  split_ifs <;> try rfl
  all_goals omega

#print axioms rowLength_cut
#print axioms gamma_column_shift
end Erdos168G1
