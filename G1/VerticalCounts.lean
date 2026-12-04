import G1.ColumnProfile
import G1.FirstFailure

namespace Erdos168G1

theorem gamma_le_colour (n c : ℕ) : gamma n c≤(colourPoints (board n) c).card := by
  by_cases hd : drop n 0=2
  · by_cases hc : c=(rowLength n 0-1)%3
    · have hl : 0<rowLength n 0 := by unfold drop at hd; omega
      have hp : (rowLength n 0-1,0)∈colourPoints (board n) c := by
        apply Finset.mem_filter.mpr
        refine ⟨(board_rows n _ _).mpr (by omega),?_⟩
        simpa only [colour,Nat.mul_zero,Nat.add_zero] using hc.symm
      have hpos := Finset.card_pos.mpr ⟨_,hp⟩
      have hg : gamma n c=1 := by simp [gamma,hd,hc]
      rw [hg]
      omega
    · simp [gamma,hd,hc]
  · by_cases hh : drop n 0=1 ∧ drop n 1=2 ∧ drop n 2=2
    · by_cases hc : c=rowLength n 0%3
      · have hl : 3≤rowLength n 0 := by
          have h0 := hh.1
          have h1 := hh.2.1
          unfold drop at h0 h1
          simp only [Nat.reduceAdd] at h0 h1
          omega
        have hp : (rowLength n 0-3,0)∈colourPoints (board n) c := by
          apply Finset.mem_filter.mpr
          refine ⟨(board_rows n _ _).mpr (by omega),?_⟩
          simp only [colour,Nat.mul_zero,Nat.add_zero]
          omega
        have hpos := Finset.card_pos.mpr ⟨_,hp⟩
        have hg : gamma n c=1 := by simp [gamma,hd,hh,hc]
        rw [hg]
        omega
      · simp [gamma,hd,hh,hc]
    · simp [gamma,hd,hh]

theorem vertical_raw_counts (n k c : ℕ) (hc : c<3)
    (h0 : colSize n 0=k+1) (h2 : colSize n 2=k)
    (h1 : colSize n 1=k ∨ colSize n 1=k+1) :
    k≤removedColumns n 3 c ∧ removedColumns n 3 c≤k+1 := by
  rw [removedColumns_sum]
  simp only [show 3=2+1 from rfl,Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add]
  rw [columnColourCount_formula n 0 c hc,columnColourCount_formula n 1 c hc,
    columnColourCount_formula n 2 c hc,h0,h2]
  have hcases : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases h1 with h1 | h1 <;> rw [h1] <;>
    (rcases hcases with rfl | rfl | rfl) <;> norm_num <;> omega

theorem vertical_A_counts (n k c : ℕ) (hc : c<3) (hk : 1≤k)
    (h0 : colSize n 0=k+1) (h1 : colSize n 1=k) (h2 : colSize n 2+1=k) :
    removedColumns n 3 c=k := by
  rw [removedColumns_sum]
  simp only [show 3=2+1 from rfl,Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add]
  rw [columnColourCount_formula n 0 c hc,columnColourCount_formula n 1 c hc,
    columnColourCount_formula n 2 c hc,h0,h1]
  have hcases : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases hcases with rfl | rfl | rfl <;> norm_num <;> omega

theorem vertical_increment (n k : ℕ) (hn : 55296<n)
    (hcounts : ∀ c, c<3 → k≤removedColumns n 3 c ∧ removedColumns n 3 c≤k+1) :
    g (n/8)+k≤g n ∧ g n≤g (n/8)+k+1 := by
  have hx : 3≤rowLength n 3 := by
    have hl := row_positive (n:=n) (b:=3) (by norm_num; omega)
    have hp : (2,3)∈board n := by apply mem_board.mpr; norm_num [weight]; omega
    have := (board_rows n 2 3).mp hp
    omega
  have hrow : 3<rowLength n 0 := by
    have hp : (3,0)∈board n := by apply mem_board.mpr; norm_num [weight]; omega
    exact (board_rows n _ _).mp hp
  have he (c : ℕ) (hc : c<3) := candidate_columns_split n 3 c hc hx hrow (gamma_le_colour (n/2^3) c)
  have he0 := he 0 (by decide)
  have he1 := he 1 (by decide)
  have he2 := he 2 (by decide)
  have hc0 := hcounts 0 (by decide)
  have hc1 := hcounts 1 (by decide)
  have hc2 := hcounts 2 (by decide)
  norm_num at he0 he1 he2
  unfold g
  omega

#print axioms gamma_le_colour
#print axioms vertical_increment
end Erdos168G1
