import G1.NumericMasks

namespace Erdos168G1

def MaskLE {h : ℕ} (s t : ColumnMask h) : Prop := ∀ i, s i=true → t i=true

theorem cube_antitone {h : ℕ} (B : ColumnMask h → ℤ)
    (hu : ∀ s i, B (Function.update s i true) ≤ B s) :
    ∀ s t, MaskLE s t → B t ≤ B s := by
  induction h with
  | zero =>
    intro s t hst
    have heq : t=s := by funext i; exact Fin.elim0 i
    rw [heq]
  | succ h ih =>
    have htail (b : Bool) : ∀ s t : ColumnMask h, MaskLE s t →
        B (Fin.cons b t) ≤ B (Fin.cons b s) := by
      apply ih (fun s => B (Fin.cons b s))
      intro s i
      have heq : Function.update (Fin.cons b s : ColumnMask (h+1)) i.succ true =
          Fin.cons b (Function.update (s : ColumnMask h) i true) := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j
        · have hz : (0 : Fin (h+1)) ≠ i.succ := by
            intro he
            have hv := congrArg Fin.val he
            simp at hv
          simp [Function.update_apply, hz]
        · simp [Function.update_apply]
      simpa only [heq] using hu (Fin.cons b s) i.succ
    intro s t hst
    have htailst : MaskLE (Fin.tail s) (Fin.tail t) := fun i hi => hst i.succ hi
    have hh := hst 0
    rw [← Fin.cons_self_tail s, ← Fin.cons_self_tail t]
    cases hs : s 0 <;> cases ht : t 0
    · exact htail false _ _ htailst
    · have he : B (Fin.cons true (Fin.tail t)) ≤ B (Fin.cons false (Fin.tail t)) := by
        simpa using hu (Fin.cons false (Fin.tail t)) 0
      exact he.trans (htail false _ _ htailst)
    · simp_all
    · exact htail true _ _ htailst

def requiredMask {h k : ℕ} (s : ColumnMask h) : ColumnMask k := fun b =>
  if hb : b.val+1<h then !(s ⟨b.val,by omega⟩ || s ⟨b.val+1,hb⟩) else false

theorem required_le_of_legal {h k : ℕ} {s : ColumnMask h} {t : ColumnMask k}
    (hl : ColumnLegal s t) : MaskLE (requiredMask s) t := by
  intro b hb
  unfold requiredMask at hb
  split_ifs at hb with hh
  · have hv := hl b hh
    cases h0 : s ⟨b.val,by omega⟩ <;> cases h1 : s ⟨b.val+1,hh⟩ <;>
      simp_all

/-- A local Boolean-lattice certificate replaces the quadratic pair enumeration.
Source checks plus single-bit antitonicity imply EVERY legal transition. -/
theorem cube_step_sound {h k : ℕ} (P : ColumnMask h → ℕ) (Q : ColumnMask k → ℕ)
    (hsrc : ∀ s, (Q (requiredMask s) : ℤ) - maskCost (requiredMask (k:=k) s) ≤ P s)
    (hmono : ∀ t i, (Q (Function.update t i true) : ℤ) - maskCost (Function.update t i true)
      ≤ (Q t : ℤ) - maskCost t) :
    ∀ s t, ColumnLegal s t → Q t ≤ P s + maskCost t := by
  intro s t hl
  have ha := cube_antitone (fun t => (Q t : ℤ)-maskCost t) hmono
    (requiredMask s) t (required_le_of_legal hl)
  have hb := hsrc s
  dsimp only at ha
  omega

#print axioms cube_step_sound
end Erdos168G1
