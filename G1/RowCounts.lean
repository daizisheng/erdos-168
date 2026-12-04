import G1.VerticalCounts
import G1.ExtendedDrops

namespace Erdos168G1
open scoped BigOperators

theorem restricted_colour_rows (n y c : ℕ) (hc : c<3) :
    restrictedCover n (colourPoints (board n) ((c+2*y)%3)) 0 y =
      colourPoints (board (n/3^y)) c := by
  ext p
  have hs := shifted_colour 0 y p
  simp only [Nat.add_zero] at hs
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
    refine ⟨(shift_mem_board n 0 y p).mpr (by simpa using hp),?_⟩
    rw [hs,hpc]

def removedRows (n y c : ℕ) : ℕ :=
  ((colourPoints (board n) c).filter (fun p => p.2<y)).card

theorem colour_rows_split (n y c : ℕ) (hc : c<3) :
    (colourPoints (board n) ((c+2*y)%3)).card =
      (colourPoints (board (n/3^y)) c).card+removedRows n y ((c+2*y)%3) := by
  have hs := cover_split (colour_cover (board n) ((c+2*y)%3) (Nat.mod_lt _ (by decide))) 0 y
  rw [restricted_colour_rows n y c hc] at hs
  simp only [Nat.zero_le,true_and,and_true,not_le] at hs
  exact hs.symm

theorem candidate_rows_split (n y c : ℕ) (hc : c<3) :
    (candidate n ((c+2*y)%3) : ℤ) = candidate (n/3^y) c+
      (removedRows n y ((c+2*y)%3) : ℤ)+gamma (n/3^y) c-gamma n ((c+2*y)%3) := by
  have hh := colour_rows_split n y c hc
  have hp := gamma_le_colour n ((c+2*y)%3)
  have hq := gamma_le_colour (n/3^y) c
  unfold candidate
  omega

theorem removedRows_sum (n y c : ℕ) :
    removedRows n y c=∑ b∈Finset.range y, rowColourCount n b c := by
  let S := (colourPoints (board n) c).filter (fun p => p.2<y)
  have hm : (S : Set Point).MapsTo Prod.snd (Finset.range y) := by
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hs := Finset.card_eq_sum_card_fiberwise hm
  change S.card=_
  rw [hs]
  apply Finset.sum_congr rfl
  intro b hb
  unfold rowColourCount
  congr 1
  ext p
  simp only [S,colourPoints,Finset.mem_filter]
  have hb' := Finset.mem_range.mp hb
  constructor
  · rintro ⟨⟨⟨hp,hc⟩,hy⟩,he⟩
    exact ⟨hp,he,hc⟩
  · rintro ⟨hp,he,hc⟩
    exact ⟨⟨⟨hp,hc⟩,by omega⟩,he⟩

theorem removedRows_one (n c : ℕ) : removedRows n 1 c=rowColourCount n 0 c := by
  rw [removedRows_sum,Finset.sum_range_one]

theorem removedRows_two (n c : ℕ) :
    removedRows n 2 c=rowColourCount n 0 c+rowColourCount n 1 c := by
  rw [removedRows_sum,show 2=1+1 from rfl,Finset.sum_range_succ,Finset.sum_range_one]

theorem removedRows_three (n c : ℕ) :
    removedRows n 3 c=rowColourCount n 0 c+rowColourCount n 1 c+rowColourCount n 2 c := by
  rw [removedRows_sum,show 3=2+1 from rfl,Finset.sum_range_succ,
    show 2=1+1 from rfl,Finset.sum_range_succ,Finset.sum_range_one]

#print axioms candidate_rows_split
end Erdos168G1
