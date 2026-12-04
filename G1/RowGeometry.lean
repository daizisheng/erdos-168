import G1.UpperCovers

namespace Erdos168G1

def rowSize (n b : ℕ) : ℕ :=
  if n / 3^b = 0 then 0 else Nat.log 2 (n / 3^b) + 1

theorem row_mem_iff (n a b : ℕ) : (a,b) ∈ board n ↔ a < rowSize n b := by
  rw [mem_board]
  change 2^a * 3^b ≤ n ↔ a < rowSize n b
  rw [← Nat.le_div_iff_mul_le (by positivity : 0 < 3^b)]
  unfold rowSize
  split_ifs with h
  · rw [h]
    have : 0 < 2^a := by positivity
    omega
  · exact (Nat.le_log_iff_pow_le (by decide) h).symm.trans (by omega)

theorem rowLength_eq_size (n b : ℕ) : rowLength n b = rowSize n b := by
  have heq : (board n).filter (fun p => p.2 = b) =
      (Finset.range (rowSize n b)).image (fun a => (a,b)) := by
    ext p
    obtain ⟨a,c⟩ := p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨hp,rfl⟩
      exact ⟨a, (row_mem_iff n _ _).mp hp, rfl, rfl⟩
    · rintro ⟨a',ha,heq,hb⟩
      subst a'; subst c
      exact ⟨(row_mem_iff n _ _).mpr ha, rfl⟩
  unfold rowLength
  rw [heq, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a a' h
    exact congrArg Prod.fst h

theorem board_rows (n : ℕ) : Rows (board n) (rowLength n) := by
  intro a b
  rw [rowLength_eq_size]
  exact row_mem_iff n a b

theorem candidate_upper (n c : ℕ) (hc : c < 3) :
    ∃ Y, IsCover (board n) Y ∧ Y.card = candidate n c := by
  unfold candidate gamma
  split_ifs with hd hc'
  · subst c
    have heq : rowLength n 1 + 2 = rowLength n 0 := by
      simp only [drop, Nat.reduceAdd] at hd
      omega
    obtain ⟨Y,hY,hcard⟩ := dead_colour_upper (board_rows n) heq
    exact ⟨Y,hY,by omega⟩
  · exact ⟨colourPoints (board n) c, colour_cover _ c hc, by omega⟩
  · rename_i hhead hcolour
    obtain ⟨h0,h1,h2⟩ := hhead
    simp only [drop, Nat.reduceAdd] at h0 h1 h2
    have hn : 2 ≤ rowLength n 2 := by omega
    have hl0 : rowLength n 0 = rowLength n 2 + 3 := by omega
    have hl1 : rowLength n 1 = rowLength n 2 + 2 := by omega
    have hl3 : rowLength n 3 = rowLength n 2 - 2 := by omega
    have hc' : c = rowLength n 2 % 3 := by omega
    rw [hc']
    refine ⟨repair122 (board n) (rowLength n 2),
      repair122_cover hn (board_rows n) hl0 hl1 rfl hl3, ?_⟩
    have := repair122_card hn (board_rows n) hl0 hl1 rfl
    omega
  · exact ⟨colourPoints (board n) c, colour_cover _ c hc, by omega⟩
  · exact ⟨colourPoints (board n) c, colour_cover _ c hc, by omega⟩

/-- Full explicit upper bound, for ALL integer cutoffs, including both repairs. -/
theorem g_upper (n : ℕ) : ∃ Y, IsCover (board n) Y ∧ Y.card = g n := by
  unfold g
  by_cases h0 : candidate n 0 ≤ min (candidate n 1) (candidate n 2)
  · rw [min_eq_left h0]
    exact candidate_upper n 0 (by decide)
  · rw [min_eq_right (by omega : min (candidate n 1) (candidate n 2) ≤ candidate n 0)]
    by_cases h1 : candidate n 1 ≤ candidate n 2
    · rw [min_eq_left h1]
      exact candidate_upper n 1 (by decide)
    · rw [min_eq_right (by omega : candidate n 2 ≤ candidate n 1)]
      exact candidate_upper n 2 (by decide)

#print axioms g_upper
end Erdos168G1
