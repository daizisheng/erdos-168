import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/-!
Paper Lemma 4.4 (`lem:bottom`), the bottom-colour inequality `|Y| ≥ N_c − |P⁰_c ∖ Y|`.
For each point `p = (a,b)` of colour `c` with `b ≥ 1`, the corner `K(a,b-1)` contains `p`
and two points of the other colours below it; these corners are pairwise disjoint and avoid
row `0`. `ownerImage` sends `p` to a point of `Y` in its corner (to `p` itself if `p ∈ Y`),
and is injective on the colour class minus the missed bottom points.
-/
namespace Erdos168G1

abbrev Point := ℕ × ℕ

def colour (p : Point) : ℕ := (p.1 + 2 * p.2) % 3

def IsCover (D Y : Finset Point) : Prop :=
  Y ⊆ D ∧ ∀ a b, (a,b) ∈ D → (a+1,b) ∈ D → (a,b+1) ∈ D →
    (a,b) ∈ Y ∨ (a+1,b) ∈ Y ∨ (a,b+1) ∈ Y

def HasLowerPairs (D : Finset Point) : Prop :=
  ∀ p ∈ D, 0 < p.2 → (p.1,p.2-1) ∈ D ∧ (p.1+1,p.2-1) ∈ D

def colourPoints (D : Finset Point) (c : ℕ) : Finset Point :=
  D.filter (fun p => colour p = c)

def missedBottom (D Y : Finset Point) (c : ℕ) : Finset Point :=
  (colourPoints D c).filter (fun p => p.2 = 0 ∧ p ∉ Y)

def ownerImage (Y : Finset Point) (p : Point) : Point :=
  if p ∈ Y then p else
  if (p.1,p.2-1) ∈ Y then (p.1,p.2-1) else (p.1+1,p.2-1)

lemma ownerImage_mem {D Y : Finset Point} (hpair : HasLowerPairs D)
    (hc : IsCover D Y) {p : Point} (hp : p ∈ D)
    (hb : p.2 = 0 → p ∈ Y) : ownerImage Y p ∈ Y := by
  by_cases hy : p ∈ Y
  · simpa [ownerImage, hy]
  have hpos : 0 < p.2 := by
    by_contra h
    exact hy (hb (by omega))
  obtain ⟨hs, he⟩ := hpair p hp hpos
  have hn : (p.1, p.2-1+1) ∈ D := by simpa [Nat.sub_add_cancel hpos] using hp
  have hit := hc.2 p.1 (p.2-1) hs he hn
  have hy' : (p.1,p.2-1+1) ∉ Y := by simpa [Nat.sub_add_cancel hpos] using hy
  by_cases hs' : (p.1,p.2-1) ∈ Y
  · simpa [ownerImage, hy, hs']
  · simp only [ownerImage, if_neg hy, if_neg hs']
    exact hit.resolve_left hs' |>.resolve_right hy'

lemma ownerImage_injective_on_colour {D Y : Finset Point} {c : ℕ} :
    Set.InjOn (ownerImage Y)
      ↑((colourPoints D c) \ missedBottom D Y c) := by
  intro p hp q hq heq
  have hpc : colour p = c := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have hqc : colour q = c := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
  have hp0 : p.2 = 0 → p ∈ Y := by
    intro hb
    by_contra hy
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hb, hy⟩)
  have hq0 : q.2 = 0 → q ∈ Y := by
    intro hb
    by_contra hy
    exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, hb, hy⟩)
  have hpPos : p ∉ Y → 0 < p.2 := by
    intro hy
    have := mt hp0 hy
    omega
  have hqPos : q ∉ Y → 0 < q.2 := by
    intro hy
    have := mt hq0 hy
    omega
  unfold ownerImage at heq
  split_ifs at heq with hpy hps hqy hqs <;>
    (try have hpp : 0 < p.2 := hpPos (by assumption)) <;>
    (try have hqp : 0 < q.2 := hqPos (by assumption)) <;>
    have hx := congrArg Prod.fst heq <;>
    have hy := congrArg Prod.snd heq <;>
    simp only [Prod.fst, Prod.snd] at hx hy <;>
    simp only [colour] at hpc hqc <;>
    apply Prod.ext <;> omega

/-- Paper Lemma 4.4 (`lem:bottom`): `N_c − |P⁰_c ∖ Y| ≤ |Y|`. -/
theorem bottom_colour_budget {D Y : Finset Point} (hpair : HasLowerPairs D)
    (hc : IsCover D Y) (c : ℕ) :
    (colourPoints D c).card - (missedBottom D Y c).card ≤ Y.card := by
  have hinj := @ownerImage_injective_on_colour D Y c
  have hmap : Set.MapsTo (ownerImage Y)
      ↑((colourPoints D c) \ missedBottom D Y c) ↑Y := by
    intro p hp
    obtain ⟨hcol, hnot⟩ := Finset.mem_sdiff.mp hp
    have hpD := (Finset.mem_filter.mp hcol).1
    apply ownerImage_mem hpair hc hpD
    intro hb
    by_contra hy
    exact hnot (Finset.mem_filter.mpr ⟨hcol, hb, hy⟩)
  have h := Finset.card_le_card_of_injOn (ownerImage Y) hmap hinj
  have hsub : missedBottom D Y c ⊆ colourPoints D c := Finset.filter_subset _ _
  simpa only [Finset.card_sdiff_of_subset hsub] using h

/-- Paper Lemma 4.4, last sentence: if `Y ⊇ P⁰_c` then `N_c ≤ |Y|`. -/
theorem whole_bottom_colour_budget {D Y : Finset Point} (hpair : HasLowerPairs D)
    (hc : IsCover D Y) (c : ℕ)
    (hbottom : ∀ p ∈ D, p.2 = 0 → colour p = c → p ∈ Y) :
    (colourPoints D c).card ≤ Y.card := by
  have hempty : missedBottom D Y c = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp, hb, hy⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpD, hpC⟩ := Finset.mem_filter.mp hp
    exact hy (hbottom p hpD hb hpC)
  simpa only [hempty, Finset.card_empty, Nat.sub_zero] using bottom_colour_budget hpair hc c

#print axioms bottom_colour_budget
#print axioms whole_bottom_colour_budget
end Erdos168G1
