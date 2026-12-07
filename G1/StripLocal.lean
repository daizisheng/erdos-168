import G1.BottomColour
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-! All local strip facts are kernel-reduced exhaustive propositions on
three bits. There is no external solver, oracle, or native_decide axiom. -/
namespace Erdos168G1.Strip

abbrev Mask := Fin 8
def bit (a : Mask) (i : ℕ) : Bool := a.val.testBit i
def pop (a : Mask) : ℕ :=
  (if bit a 0 then 1 else 0) + (if bit a 1 then 1 else 0) + (if bit a 2 then 1 else 0)
def phi (a : Mask) : ℕ := if a = 0 then 1 else 0
def Legal (a b : Mask) : Prop :=
  (bit a 0 = true ∨ bit a 1 = true ∨ bit b 0 = true) ∧
  (bit a 1 = true ∨ bit a 2 = true ∨ bit b 1 = true)
instance (a b : Mask) : Decidable (Legal a b) := inferInstanceAs (Decidable (_ ∧ _))

def ZeroStep (a b : Mask) : Prop := Legal a b ∧ pop b + phi b = 1 + phi a
instance (a b : Mask) : Decidable (ZeroStep a b) := inferInstanceAs (Decidable (_ ∧ _))

def Small (a : Mask) : Prop := a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4
instance (a : Mask) : Decidable (Small a) := inferInstanceAs (Decidable (_ ∨ _))
def Singleton (a : Mask) : Prop := a = 1 ∨ a = 2 ∨ a = 4
instance (a : Mask) : Decidable (Singleton a) := inferInstanceAs (Decidable (_ ∨ _))

theorem initial_charge (a : Mask) : 1 ≤ pop a + phi a := by
  have h : ∀ a : Mask, 1 ≤ pop a + phi a := by decide
  exact h a

theorem transition_charge (a b : Mask) (h : Legal a b) :
    1 + phi a ≤ pop b + phi b := by
  have h' : ∀ a b : Mask, Legal a b → 1 + phi a ≤ pop b + phi b := by decide
  exact h' a b h

theorem initial_zero_small (a : Mask) (h : pop a + phi a = 1) : Small a := by
  have h' : ∀ a : Mask, pop a + phi a = 1 → Small a := by decide
  exact h' a h

theorem zero_step_small (a b : Mask) (h : Small a) (hs : ZeroStep a b) : Small b := by
  have h' : ∀ a b : Mask, Small a → ZeroStep a b → Small b := by decide
  exact h' a b h hs

theorem double_prev (a : Mask) (h : ZeroStep a 3) : a = 0 := by
  have h' : ∀ a : Mask, ZeroStep a 3 → a = 0 := by decide
  exact h' a h

def stepCharge (a b : Mask) : ℤ := (pop b : ℤ) - 1 + phi b - phi a
def firstCharge (a : Mask) : ℤ := (pop a : ℤ) - 1 + phi a

theorem stepCharge_nonneg (a b : Mask) (h : Legal a b) : 0 ≤ stepCharge a b := by
  have := transition_charge a b h
  unfold stepCharge
  omega

theorem firstCharge_nonneg (a : Mask) : 0 ≤ firstCharge a := by
  have := initial_charge a
  unfold firstCharge
  omega

def chargesFrom (a : Mask) : List Mask → ℤ
  | [] => 0
  | b :: bs => stepCharge a b + chargesFrom b bs

def lastFrom (a : Mask) : List Mask → Mask
  | [] => a
  | b :: bs => lastFrom b bs

def LegalFrom (a : Mask) : List Mask → Prop
  | [] => True
  | b :: bs => Legal a b ∧ LegalFrom b bs

theorem chargesFrom_nonneg (a : Mask) (bs : List Mask) (h : LegalFrom a bs) :
    0 ≤ chargesFrom a bs := by
  induction bs generalizing a with
  | nil => simp [chargesFrom]
  | cons b bs ih =>
    have hstep := stepCharge_nonneg a b h.1
    have htail := ih b h.2
    simp only [chargesFrom]
    omega

theorem telescoping (a : Mask) (bs : List Mask) :
    (pop a : ℤ) + (bs.map (fun b => (pop b : ℤ))).sum - (bs.length+1) =
    firstCharge a + chargesFrom a bs - phi (lastFrom a bs) := by
  induction bs generalizing a with
  | nil => simp [firstCharge, chargesFrom, lastFrom]
  | cons b bs ih =>
    have ht := ih b
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      chargesFrom, lastFrom, firstCharge, stepCharge] at *
    push_cast
    omega

theorem full_rows_lower (a : Mask) (bs : List Mask) (h : LegalFrom a bs) :
    (bs.length + 1 : ℤ) ≤ (pop a : ℤ) + (bs.map (fun b => (pop b : ℤ))).sum +
      phi (lastFrom a bs) := by
  have := telescoping a bs
  have := firstCharge_nonneg a
  have := chargesFrom_nonneg a bs h
  omega

#print axioms full_rows_lower
end Erdos168G1.Strip
