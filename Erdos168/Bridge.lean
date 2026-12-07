import G1.Complete
import Erdos168.PartI

/-!
# Bridge: the G1 development discharges the hypothesis of `erdos168_part_i_explicit`

`Erdos168.PartI` (formal-conjectures' `F`, the GSW decomposition, the table below 256 and the
explicit limit) states its main theorem under the hypothesis `∀ m ≥ 256, tau m = g1val m`.
`G1` proves, for every integer `n ≥ 256`, that the original corner-cover problem on `board n`
has minimum exactly `g n`.  The two developments use literally the same definitions of
`weight`, `board`, `IsCover`, `colour`, `rowLength`, `drop` and `gamma` (in the namespaces
`Erdos168` and `Erdos168G1` respectively); this file checks that by `rfl` and transfers G1.
-/

namespace Erdos168

theorem board_eq_G1 (n : ℕ) : board n = Erdos168G1.board n := rfl

theorem isCover_iff_G1 (D Y : Finset Point) : IsCover D Y ↔ Erdos168G1.IsCover D Y := Iff.rfl

theorem g1val_eq_G1 (n : ℕ) : g1val n = Erdos168G1.g n := rfl

/-- If G1 holds at `n` then the `sInf`-defined cover number equals the G1 value. -/
theorem tau_eq_of_G1At {n : ℕ} (h : Erdos168G1.G1At n) : tau n = g1val n := by
  rw [g1val_eq_G1]
  obtain ⟨⟨Y, hY, hcard⟩, hlow⟩ := h
  have hmem : Erdos168G1.g n ∈ {k | ∃ Y, IsCover (board n) Y ∧ Y.card = k} :=
    ⟨Y, hY, hcard⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro k ⟨Z, hZ, rfl⟩
  exact hlow Z hZ

/-- The hypothesis of `erdos168_part_i_explicit`, proved. -/
theorem tau_eq_g1val (m : ℕ) (hm : 256 ≤ m) : tau m = g1val m :=
  tau_eq_of_G1At (Erdos168G1.g1_integer m hm)

/-- Paper Theorem `thm:G1` for every integer cutoff `n ≥ 0`. -/
theorem tau_eq_g1val_all (n : ℕ) : tau n = g1val n :=
  tau_eq_g1val_of_large tau_eq_g1val n

/-- G1 in the form of the G1 development, for every integer cutoff `n ≥ 0`. -/
theorem g1At_all (n : ℕ) : Erdos168G1.G1At n := by
  obtain ⟨Y, hY, hcard⟩ := tau_attained n
  refine ⟨⟨Y, hY, ?_⟩, fun Z hZ => ?_⟩
  · rw [hcard, tau_eq_g1val_all]; rfl
  · have h := tau_le_card_of_cover (t := n) (Y := Z) hZ
    rw [tau_eq_g1val_all] at h
    exact h

/-- Paper Theorem `thm:G1`: for every real `t ≥ 0`, the minimum size of a cover of `D_t`
is `g(t)`; an optimal cover exists and every cover has at least `g(t)` points. -/
theorem minimum_corner_cover_real_all (t : ℝ) :
    (∃ Y, Erdos168G1.IsCover (Erdos168G1.realBoard t) Y ∧ Y.card = Erdos168G1.realG t) ∧
    ∀ Y, Erdos168G1.IsCover (Erdos168G1.realBoard t) Y → Erdos168G1.realG t ≤ Y.card :=
  (Erdos168G1.real_iff_integer t).mpr (g1At_all ⌊t⌋₊)

end Erdos168

#print axioms Erdos168.tau_eq_g1val_all
#print axioms Erdos168.minimum_corner_cover_real_all
