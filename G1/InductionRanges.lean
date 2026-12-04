import G1.ShiftGeometry
import G1.ColumnGeometry

namespace Erdos168G1

def inductionCuts : List Point :=
  [(1,0),(2,0),(3,0),(0,1),(0,2),(0,3),(0,4),(1,1),(1,4)]

theorem induction_cut_in_range (n : ℕ) (hn : 55296<n) (p : Point)
    (hp : p∈inductionCuts) : 256≤n/(2^p.1*3^p.2) ∧ n/(2^p.1*3^p.2)<n := by
  simp only [inductionCuts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num <;> omega

theorem q11_above_short_recurrence (n : ℕ) (hn : 55296<n) : 6912≤n/6 := by omega

theorem large_row_bounds (n : ℕ) (hn : 55296<n) :
    13≤rowLength n 2 ∧ 9≤rowLength n 4 ∧ 8≤rowLength n 5 := by
  have h2 : 12<rowLength n 2 := by
    apply (board_rows n 12 2).mp
    apply mem_board.mpr
    norm_num [weight]
    omega
  have h4 : 8<rowLength n 4 := by
    apply (board_rows n 8 4).mp
    apply mem_board.mpr
    norm_num [weight]
    omega
  have h5 : 7<rowLength n 5 := by
    apply (board_rows n 7 5).mp
    apply mem_board.mpr
    norm_num [weight]
    omega
  omega

#print axioms induction_cut_in_range
end Erdos168G1
