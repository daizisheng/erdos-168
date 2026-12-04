import G1.HorizontalCrossings

namespace Erdos168G1
open Strip Words

/-- Equality in the crossing injection determines every selected fourth-row point. -/
theorem horizontal_crossing_exhaustion {D Y : Finset Point} (hY : IsCover D Y)
    {n : ℕ} {kind : CapKind} (hn : 2≤n)
    (hs : HasStripShape (transpose D) n kind)
    (he : (Y.filter (fun p => p.2<3)).card=n+capOffset kind)
    (hv : Valid (horizontalWord Y n))
    (hrow : ∀ a, a+2<n → (a,3)∈D)
    (heq : selectedRow Y 3+first .M (horizontalWord Y n)+last .M (horizontalWord Y n)=
      count .M (horizontalWord Y n))
    (a : ℕ) (ha : (a,3)∈Y) : (horizontalWord Y n)[a+1]?=some .M := by
  let I := internalPositions .M (horizontalWord Y n)
  let f : ℕ → Point := fun i => (i-1,3)
  have hlen := horizontalWord_length Y n
  have hc := internal_positions_card .M (horizontalWord Y n) (by omega)
  have hI : I.card=selectedRow Y 3 := by
    dsimp only [I]
    omega
  have hsub : I.image f ⊆ Y.filter (fun p => p.2=3) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hp,h0,h1⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,hm⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨horizontal_internal_M_forced hY (by omega) hs he hv
      i h0 (by omega) hm (hrow (i-1) (by omega)),rfl⟩
  have hinj : Set.InjOn f (↑I : Set ℕ) := by
    intro i hi j hj hh
    have hi0 := (Finset.mem_filter.mp hi).2.1
    have hj0 := (Finset.mem_filter.mp hj).2.1
    have hx := congrArg Prod.fst hh
    dsimp only [f] at hx
    omega
  have hcard : (I.image f).card=(Y.filter (fun p => p.2=3)).card := by
    rw [Finset.card_image_of_injOn hinj,hI]
    rfl
  have hall : I.image f=Y.filter (fun p => p.2=3) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hp : (a,3)∈I.image f := by rw [hall]; exact Finset.mem_filter.mpr ⟨ha,rfl⟩
  obtain ⟨i,hi,hia⟩ := Finset.mem_image.mp hp
  obtain ⟨hp,h0,_⟩ := Finset.mem_filter.mp hi
  obtain ⟨_,hm⟩ := Finset.mem_filter.mp hp
  have hx := congrArg Prod.fst hia
  dsimp only [f] at hx
  have hei : i=a+1 := by omega
  simpa only [hei] using hm

#print axioms horizontal_crossing_exhaustion
end Erdos168G1
