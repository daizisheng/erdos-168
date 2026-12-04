import G1.ColumnGeometry
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

namespace Erdos168G1

/-- Balanced exhaustive enumeration of ALL masks, proved by induction on bit count.
The recursion depth is the number of bits, not the number of masks. -/
def checkMasks : (h : ℕ) → (ColumnMask h → Bool) → Bool
  | 0, p => p Fin.elim0
  | h+1, p => checkMasks h (fun s => p (Fin.cons false s)) &&
      checkMasks h (fun s => p (Fin.cons true s))

theorem checkMasks_sound (h : ℕ) (p : ColumnMask h → Bool)
    (hc : checkMasks h p = true) : ∀ s, p s = true := by
  induction h with
  | zero =>
    intro s
    have heq : s = Fin.elim0 := by funext i; exact Fin.elim0 i
    simpa only [heq,checkMasks] using hc
  | succ h ih =>
    have hs : checkMasks h (fun t => p (Fin.cons false t)) = true ∧
        checkMasks h (fun t => p (Fin.cons true t)) = true := by
      simpa only [checkMasks, Bool.and_eq_true] using hc
    intro s
    have heq := Fin.cons_self_tail s
    cases hb : s 0 with
    | false =>
      have hv := ih (fun t => p (Fin.cons false t)) hs.1 (Fin.tail s)
      rw [hb] at heq
      simpa only [heq] using hv
    | true =>
      have hv := ih (fun t => p (Fin.cons true t)) hs.2 (Fin.tail s)
      rw [hb] at heq
      simpa only [heq] using hv

theorem masks_decide {h : ℕ} (P : ColumnMask h → Prop) [DecidablePred P]
    (hc : checkMasks h (fun s => decide (P s)) = true) : ∀ s, P s := by
  intro s
  exact of_decide_eq_true (checkMasks_sound h _ hc s)

def checkPairs (h k : ℕ) (p : ColumnMask h → ColumnMask k → Bool) : Bool :=
  checkMasks h (fun s => checkMasks k (fun t => p s t))

theorem pairs_decide {h k : ℕ} (P : ColumnMask h → ColumnMask k → Prop)
    [∀ s t, Decidable (P s t)]
    (hc : checkPairs h k (fun s t => decide (P s t)) = true) : ∀ s t, P s t := by
  intro s t
  exact of_decide_eq_true (checkMasks_sound k _ (checkMasks_sound h _ hc s) t)

theorem masks_cons {h : ℕ} (P : ColumnMask (h+1) → Prop)
    (hf : ∀ s, P (Fin.cons false s)) (ht : ∀ s, P (Fin.cons true s)) : ∀ s, P s := by
  intro s
  have heq := Fin.cons_self_tail s
  cases hb : s 0 with
  | false =>
    rw [hb] at heq
    exact heq ▸ hf (Fin.tail s)
  | true =>
    rw [hb] at heq
    exact heq ▸ ht (Fin.tail s)

#print axioms checkMasks_sound
#print axioms pairs_decide
end Erdos168G1
