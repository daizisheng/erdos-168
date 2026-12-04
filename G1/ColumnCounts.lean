import G1.ShiftGeometry

namespace Erdos168G1

theorem restricted_colour_columns (n x c : ℕ) (hc : c<3) :
    restrictedCover n (colourPoints (board n) ((c+x)%3)) x 0 =
      colourPoints (board (n/2^x)) c := by
  ext p
  have hs := shifted_colour x 0 p
  simp only [Nat.mul_zero,Nat.add_zero] at hs
  have hpcol : colour p<3 := Nat.mod_lt _ (by decide)
  constructor
  · intro hp
    obtain ⟨hp,hpc⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hpc⟩ := Finset.mem_filter.mp hpc
    apply Finset.mem_filter.mpr
    refine ⟨by simpa using hp,?_⟩
    omega
  · intro hp
    obtain ⟨hp,hpc⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨by simpa using hp,?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨(shift_mem_board n x 0 p).mpr (by simpa using hp),?_⟩
    rw [hs,hpc]

def removedColumns (n x c : ℕ) : ℕ :=
    ((colourPoints (board n) c).filter (fun p => p.1<x)).card

theorem colour_columns_split (n x c : ℕ) (hc : c<3) :
    (colourPoints (board n) ((c+x)%3)).card =
      (colourPoints (board (n/2^x)) c).card + removedColumns n x ((c+x)%3) := by
  have hs := cover_split (colour_cover (board n) ((c+x)%3) (Nat.mod_lt _ (by decide))) x 0
  rw [restricted_colour_columns n x c hc] at hs
  simp only [Nat.zero_le,true_and,and_true,not_le] at hs
  exact hs.symm

theorem candidate_columns_split (n x c : ℕ) (hc : c<3)
    (hx : x≤rowLength n 3) (hrow : x<rowLength n 0)
    (hsafe : gamma (n/2^x) c ≤ (colourPoints (board (n/2^x)) c).card) :
    candidate n ((c+x)%3) = candidate (n/2^x) c + removedColumns n x ((c+x)%3) := by
  have hcount := colour_columns_split n x c hc
  have hgamma := gamma_column_shift n x c hc hx hrow
  unfold candidate
  rw [hcount,← hgamma]
  omega

#print axioms colour_columns_split
#print axioms candidate_columns_split
end Erdos168G1
