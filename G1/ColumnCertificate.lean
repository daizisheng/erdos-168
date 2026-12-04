import G1.RowGeometry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

namespace Erdos168G1
open scoped BigOperators

/-- An exact column state. The domain is all actual rows in that column. -/
abbrev ColumnMask (h : ℕ) := Fin h → Bool

def maskCost {h : ℕ} (s : ColumnMask h) : ℕ :=
  (Finset.univ.filter (fun b => s b = true)).card

def maskValue {h : ℕ} (s : ColumnMask h) : ℕ :=
  (List.ofFn s).foldr (fun b v => b.toNat + 2*v) 0

/-- Checks exactly those original UP corners whose right point is in the new column. -/
def ColumnLegal {h k : ℕ} (s : ColumnMask h) (t : ColumnMask k) : Prop :=
  ∀ b : Fin k, ∀ hb : b.val+1 < h,
    s ⟨b.val, by omega⟩ = true ∨ s ⟨b.val+1,hb⟩ = true ∨ t b = true

instance {h k : ℕ} (s : ColumnMask h) (t : ColumnMask k) :
    Decidable (ColumnLegal s t) := inferInstanceAs (Decidable (∀ b : Fin k, _))

def ColumnShape (D : Finset Point) (w : ℕ) (height : ℕ → ℕ) : Prop :=
  ∀ a b, (a,b) ∈ D ↔ a < w ∧ b < height a

def coverMask (Y : Finset Point) (height : ℕ → ℕ) (a : ℕ) : ColumnMask (height a) :=
  fun b => decide ((a,b.val) ∈ Y)

theorem coverMask_legal {D Y : Finset Point} {w : ℕ} {height : ℕ → ℕ}
    (hshape : ColumnShape D w height) (hY : IsCover D Y)
    {a : ℕ} (ha : a+1 < w) :
    ColumnLegal (coverMask Y height a) (coverMask Y height (a+1)) := by
  intro b hb
  have h0 : (a,b.val) ∈ D := (hshape _ _).mpr ⟨by omega, by omega⟩
  have h1 : (a+1,b.val) ∈ D := (hshape _ _).mpr ⟨ha,b.isLt⟩
  have h2 : (a,b.val+1) ∈ D := (hshape _ _).mpr ⟨by omega,hb⟩
  have h := hY.2 _ _ h0 h1 h2
  simpa only [coverMask, decide_eq_true_eq] using (Or.imp_right Or.symm h)

theorem maskCost_coverMask {D Y : Finset Point} {w : ℕ} {height : ℕ → ℕ}
    (hshape : ColumnShape D w height) (hY : Y ⊆ D) (a : ℕ) :
    maskCost (coverMask Y height a) = (Y.filter (fun p => p.1 = a)).card := by
  unfold maskCost
  apply Finset.card_bij (fun b _ => (a,b.val))
  · intro b hb
    have hy : (a,b.val) ∈ Y := by
      simpa only [coverMask, decide_eq_true_eq] using (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨hy,rfl⟩
  · intro b hb c hc heq
    apply Fin.ext
    exact congrArg Prod.snd heq
  · intro p hp
    obtain ⟨hpY,hpa⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpa',hpb⟩ := (hshape p.1 p.2).mp (hY hpY)
    have hpb' : p.2 < height a := by simpa only [hpa] using hpb
    refine ⟨⟨p.2,hpb'⟩, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [coverMask, decide_eq_true_eq, ← hpa, Prod.mk.eta] using hpY
    · exact Prod.ext hpa.symm rfl

theorem cover_card_sum_columns {D Y : Finset Point} {w : ℕ} {height : ℕ → ℕ}
    (hshape : ColumnShape D w height) (hY : Y ⊆ D) :
    Y.card = ∑ a ∈ Finset.range w, maskCost (coverMask Y height a) := by
  have hm : (Y : Set Point).MapsTo Prod.fst (Finset.range w) := by
    intro p hp
    exact Finset.mem_range.mpr ((hshape _ _).mp (hY hp)).1
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro a ha
  exact (maskCost_coverMask hshape hY a).symm

/-- The certificate contains only inequalities, not an optimizer or a claimed answer. -/
structure ColumnLowerCertificate (w : ℕ) (height : ℕ → ℕ) (bound : ℕ) where
  potential : (a : ℕ) → ColumnMask (height a) → ℕ
  initial : ∀ s, potential 0 s ≤ maskCost s
  step : ∀ a, a+1 < w → ∀ s t, ColumnLegal s t →
    potential (a+1) t ≤ potential a s + maskCost t
  terminal : ∀ s, bound ≤ potential (w-1) s

theorem column_certificate_sound {D Y : Finset Point} {w bound : ℕ}
    {height : ℕ → ℕ} (hw : 0 < w) (hshape : ColumnShape D w height)
    (cert : ColumnLowerCertificate w height bound) (hY : IsCover D Y) :
    bound ≤ Y.card := by
  have hpath : ∀ a, a < w →
      cert.potential a (coverMask Y height a) ≤
        ∑ i ∈ Finset.range (a+1), maskCost (coverMask Y height i) := by
    intro a
    induction a with
    | zero =>
      intro ha
      simpa only [Nat.zero_add, Finset.sum_range_one] using cert.initial (coverMask Y height 0)
    | succ a ih =>
      intro ha
      have hi := ih (by omega)
      have hs := cert.step a ha _ _ (coverMask_legal hshape hY ha)
      rw [Finset.sum_range_succ]
      omega
  have ht := cert.terminal (coverMask Y height (w-1))
  have hp := hpath (w-1) (by omega)
  have heq : w-1+1 = w := by omega
  rw [heq] at hp
  rw [cover_card_sum_columns hshape hY.1]
  exact ht.trans hp

#print axioms column_certificate_sound
end Erdos168G1
