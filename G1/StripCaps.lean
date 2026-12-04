import G1.StripNormalization
import Mathlib.Tactic.DeriveFintype

namespace Erdos168G1.Strip

inductive CapKind | A | B | C | H212 | H122 | H221 deriving DecidableEq, Fintype
abbrev CapMask := Fin 64
def cb (c : CapMask) (i : ℕ) : Bool := c.val.testBit i
def cv (c : CapMask) (i : ℕ) : ℕ := if cb c i then 1 else 0
def capCost (c : CapMask) : ℕ := cv c 0+cv c 1+cv c 2+cv c 3+cv c 4+cv c 5
def capFirst (c : CapMask) : ℕ := cv c 0+cv c 2+cv c 4+cv c 5
def capSecond (c : CapMask) : ℕ := cv c 1+cv c 3
def capAllowed : CapKind → ℕ
  | .A => 7 | .B => 1 | .C => 3 | .H212 => 23 | .H122 => 31 | .H221 => 63
def capOffset : CapKind → ℕ
  | .B | .C => 0 | _ => 1

/-- Six positions are (0,0),(1,0),(0,1),(1,1),(0,2),(0,3)
relative to the cap origin. Missing positions MUST be unselected. -/
def CapLegal (kind : CapKind) (a : Mask) (c : CapMask) : Prop :=
  c.val &&& capAllowed kind = c.val ∧
  (bit a 0=true ∨ bit a 1=true ∨ cb c 0=true) ∧
  (kind=.B ∨ bit a 1=true ∨ bit a 2=true ∨ cb c 1=true) ∧
  (kind=.B ∨ kind=.C ∨ cb c 0=true ∨ cb c 1=true ∨ cb c 2=true) ∧
  (kind≠.H122 ∧ kind≠.H221 ∨ cb c 2=true ∨ cb c 3=true ∨ cb c 4=true)
instance (kind : CapKind) (a : Mask) (c : CapMask) : Decidable (CapLegal kind a c) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem cap_bound (kind : CapKind) (a : Mask) (c : CapMask) (h : CapLegal kind a c) :
    capOffset kind+phi a≤capCost c := by
  have hc : ∀ kind a c, CapLegal kind a c → capOffset kind+phi a≤capCost c := by decide +kernel
  exact hc kind a c h

theorem cap_B_zero (a : Mask) (c : CapMask) (h : CapLegal .B a c)
    (ha : Singleton a) (hc : capCost c=0) : a=1 ∨ a=2 := by
  have ht : ∀ a c, CapLegal .B a c → Singleton a → capCost c=0 → a=1 ∨ a=2 := by decide
  exact ht a c h ha hc

theorem cap_C_zero (a : Mask) (c : CapMask) (h : CapLegal .C a c)
    (ha : Small a) (hc : capCost c=phi a) : normalizeMask a=2 ∧ capCost c=0 := by
  have ht : ∀ a c, CapLegal .C a c → Small a → capCost c=phi a → normalizeMask a=2 ∧ capCost c=0 := by decide
  exact ht a c h ha hc

theorem cap_double_one (kind : CapKind) (hk : kind=.H122 ∨ kind=.H221)
    (a : Mask) (c : CapMask) (h : CapLegal kind a c)
    (ha : Singleton a) (hc : capCost c=1) : a=2 ∧ c=4 := by
  have ht : ∀ kind a c, (kind=.H122 ∨ kind=.H221) → CapLegal kind a c →
      Singleton a → capCost c=1 → a=2 ∧ c=4 := by decide +kernel
  exact ht kind a c hk h ha hc

theorem cap_double_empty (kind : CapKind) (hk : kind=.H122 ∨ kind=.H221)
    (c : CapMask) (h : CapLegal kind 0 c) : 3≤capCost c := by
  have ht : ∀ kind c, (kind=.H122 ∨ kind=.H221) → CapLegal kind 0 c → 3≤capCost c := by decide
  exact ht kind c hk h

theorem cap_212_one (a : Mask) (c : CapMask) (h : CapLegal .H212 a c)
    (ha : Singleton a) (hc : capCost c=1) :
    capFirst c+capSecond c=1 ∧ (a=4 → capFirst c=1) ∧ (a=1 → capSecond c=1) := by
  have ht : ∀ a c, CapLegal .H212 a c → Singleton a → capCost c=1 →
      capFirst c+capSecond c=1 ∧ (a=4 → capFirst c=1) ∧ (a=1 → capSecond c=1) := by decide
  exact ht a c h ha hc

/-- Full strip bound including every allowed cap type, for arbitrary length. -/
theorem capped_strip_lower (a : Mask) (bs : List Mask) (kind : CapKind) (cap : CapMask)
    (hrows : LegalFrom a bs) (hcap : CapLegal kind (lastFrom a bs) cap) :
    (bs.length+1+capOffset kind : ℤ) ≤
      (pop a : ℤ)+(bs.map (fun b => (pop b : ℤ))).sum+capCost cap := by
  have hr := full_rows_lower a bs hrows
  have hc := cap_bound kind _ cap hcap
  omega

theorem charges_zero_from (a : Mask) (bs : List Mask) (h : LegalFrom a bs)
    (hz : chargesFrom a bs=0) : ZeroFrom a bs := by
  induction bs generalizing a with
  | nil => trivial
  | cons b bs ih =>
    have hs := stepCharge_nonneg a b h.1
    have ht := chargesFrom_nonneg b bs h.2
    have hstep : stepCharge a b=0 := by simp only [chargesFrom] at hz; omega
    have htail : chargesFrom b bs=0 := by simp only [chargesFrom] at hz; omega
    refine ⟨⟨h.1,?_⟩,ih b h.2 htail⟩
    unfold stepCharge at hstep
    omega

theorem capped_strip_equality (a : Mask) (bs : List Mask) (kind : CapKind) (cap : CapMask)
    (hrows : LegalFrom a bs) (hcap : CapLegal kind (lastFrom a bs) cap)
    (heq : (pop a : ℤ)+(bs.map (fun b => (pop b : ℤ))).sum+capCost cap =
      bs.length+1+capOffset kind) :
    pop a+phi a=1 ∧ ZeroFrom a bs ∧ capCost cap=capOffset kind+phi (lastFrom a bs) := by
  have hb := firstCharge_nonneg a
  have hs := chargesFrom_nonneg a bs hrows
  have hc := cap_bound kind _ cap hcap
  have ht := telescoping a bs
  have hfirst : firstCharge a=0 := by omega
  have hsum : chargesFrom a bs=0 := by omega
  refine ⟨?_,charges_zero_from a bs hrows hsum,?_⟩
  · unfold firstCharge at hfirst; omega
  · omega

#print axioms capped_strip_lower
#print axioms cap_double_one
#print axioms capped_strip_equality
end Erdos168G1.Strip
