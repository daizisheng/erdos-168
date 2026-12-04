import G1.RowGeometry
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

namespace Erdos168G1

def MinimumCover (D Y : Finset Point) : Prop :=
  IsCover D Y ∧ ∀ Z, IsCover D Z → Y.card ≤ Z.card

def MaxColourMinimum (D Y : Finset Point) : Prop :=
  MinimumCover D Y ∧ ∀ Z, IsCover D Z → Z.card = Y.card →
    (colourPoints Z 0).card ≤ (colourPoints Y 0).card

theorem exists_max_colour_minimum (D : Finset Point) : ∃ Y, MaxColourMinimum D Y := by
  classical
  let covers := D.powerset.filter (IsCover D)
  have hD : IsCover D D := ⟨fun _ h => h, fun _ _ h _ _ => Or.inl h⟩
  have hmemD : D ∈ covers := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl),hD⟩
  obtain ⟨Y,hY,hmin⟩ := Finset.exists_min_image covers Finset.card ⟨D,hmemD⟩
  let mins := covers.filter (fun Z => Z.card = Y.card)
  have hYmin : Y ∈ mins := Finset.mem_filter.mpr ⟨hY,rfl⟩
  obtain ⟨Z,hZ,hmax⟩ := Finset.exists_max_image mins
    (fun W => (colourPoints W 0).card) ⟨Y,hYmin⟩
  have hZ' := Finset.mem_filter.mp hZ
  have hcZ : IsCover D Z := (Finset.mem_filter.mp hZ'.1).2
  refine ⟨Z,⟨hcZ,?_⟩,?_⟩
  · intro W hW
    have hwmem : W ∈ covers := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW.1,hW⟩
    have := hmin W hwmem
    omega
  · intro W hW hwcard
    apply hmax W
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW.1,hW⟩,
      hwcard.trans hZ'.2⟩

def DominatesCorners (D : Finset Point) (p q : Point) : Prop :=
  ∀ a b, (a,b) ∈ D → (a+1,b) ∈ D → (a,b+1) ∈ D →
    (p=(a,b) ∨ p=(a+1,b) ∨ p=(a,b+1)) →
    (q=(a,b) ∨ q=(a+1,b) ∨ q=(a,b+1))

theorem replace_dominated {D Y : Finset Point} {p q : Point}
    (hc : IsCover D Y) (hq : q ∈ D) (hd : DominatesCorners D p q) :
    IsCover D (insert q (Y.erase p)) := by
  refine ⟨Finset.insert_subset hq ((Finset.erase_subset _ _).trans hc.1), ?_⟩
  intro a b ha he hn
  by_cases hp : p=(a,b) ∨ p=(a+1,b) ∨ p=(a,b+1)
  · rcases hd a b ha he hn hp with h | h | h
    · left; exact Finset.mem_insert.mpr (Or.inl h.symm)
    · right; left; exact Finset.mem_insert.mpr (Or.inl h.symm)
    · right; right; exact Finset.mem_insert.mpr (Or.inl h.symm)
  · push_neg at hp
    rcases hc.2 a b ha he hn with h | h | h
    · left; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hp.1,h⟩)
    · right; left; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hp.2.1,h⟩)
    · right; right; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hp.2.2,h⟩)

/-- SAME minimum, with only the advertised colour extremum. No uniqueness or
intersection of independently normalized minima is assumed. -/
theorem max_min_omits_dominated {D Y : Finset Point} (hm : MaxColourMinimum D Y)
    {p q : Point} (hq : q ∈ D) (hcq : colour q = 0) (hcp : colour p ≠ 0)
    (hd : DominatesCorners D p q) : p ∉ Y := by
  intro hp
  have hcover := replace_dominated hm.1.1 hq hd
  have hcard := Finset.card_erase_add_one hp
  have hsize := Finset.card_insert_le q (Y.erase p)
  have hmin := hm.1.2 _ hcover
  have heq : (insert q (Y.erase p)).card = Y.card := by omega
  have hqnot : q ∉ Y := by
    intro hqy
    have hqp : q ≠ p := by intro h; exact hcp (h ▸ hcq)
    have hh : q ∈ Y.erase p := Finset.mem_erase.mpr ⟨hqp,hqy⟩
    rw [Finset.card_insert_of_mem hh] at heq
    omega
  have hcol : colourPoints (insert q (Y.erase p)) 0 = insert q (colourPoints Y 0) := by
    ext z
    simp only [colourPoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hz,hcz⟩
      rcases hz with rfl | ⟨hne,hz⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hz,hcz⟩
    · rintro (rfl | ⟨hz,hcz⟩)
      · exact ⟨Or.inl rfl,hcq⟩
      · refine ⟨Or.inr ⟨?_,hz⟩,hcz⟩
        intro he
        exact hcp (he ▸ hcz)
  have hqnotc : q ∉ colourPoints Y 0 := fun h => hqnot (Finset.mem_filter.mp h).1
  have hmcol := hm.2 _ hcover heq
  rw [hcol, Finset.card_insert_of_notMem hqnotc] at hmcol
  omega

theorem head122_tip_dominated {D : Finset Point} {l : ℕ → ℕ} {n : ℕ}
    (hn : 5 ≤ n) (hrows : Rows D l)
    (h4 : l 4 = n-3) (h5 : l 5 = n-5) :
    DominatesCorners D (n-4,4) (n-4,3) := by
  intro a b ha he hh hp
  have her := (hrows (a+1) b).mp he
  have hhr := (hrows a (b+1)).mp hh
  rcases hp with hp | hp | hp
  · have hx := congrArg Prod.fst hp
    have hy := congrArg Prod.snd hp
    simp only at hx hy
    subst b
    omega
  · have hx := congrArg Prod.fst hp
    have hy := congrArg Prod.snd hp
    simp only at hx hy
    subst b
    change a < l 5 at hhr
    omega
  · have hx := congrArg Prod.fst hp
    have hy := congrArg Prod.snd hp
    simp only at hx hy
    left
    apply Prod.ext <;> simp only <;> omega

#print axioms exists_max_colour_minimum
#print axioms max_min_omits_dominated
end Erdos168G1
