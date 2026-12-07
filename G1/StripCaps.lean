import G1.StripNormalization
import Mathlib.Tactic.DeriveFintype

namespace Erdos168G1.Strip

/-- Paper §5, the four cap types. The excess lengths `(η₀,η₁,η₂)` are
`A = (2,1,0)`, `B = (1,0,0)`, `C = (1,1,0)`, `H = (3,2,0)`. -/
inductive CapKind | A | B | C | H deriving DecidableEq, Fintype
abbrev CapMask := Fin 32
def cb (c : CapMask) (i : ℕ) : Bool := c.val.testBit i
def cv (c : CapMask) (i : ℕ) : ℕ := if cb c i then 1 else 0
def capCost (c : CapMask) : ℕ := cv c 0+cv c 1+cv c 2+cv c 3+cv c 4
def capFirst (c : CapMask) : ℕ := cv c 0+cv c 2+cv c 4
def capSecond (c : CapMask) : ℕ := cv c 1+cv c 3
def capAllowed : CapKind → ℕ
  | .A => 7 | .B => 1 | .C => 3 | .H => 31
/-- The offset `o` of the cap type. -/
def capOffset : CapKind → ℕ
  | .B | .C => 0 | _ => 1

/-- Five positions are (0,0),(1,0),(0,1),(1,1),(0,2)
relative to the cap origin (lane, layer - m). Missing positions MUST be unselected.
The conjuncts are the cap corners `K(0,m-1)`, `K(1,m-1)` and the corners inside the cap,
`K(0,m)` (types A, H) and `K(0,m+1)` (type H). -/
def CapLegal (kind : CapKind) (a : Mask) (c : CapMask) : Prop :=
  c.val &&& capAllowed kind = c.val ∧
  (bit a 0=true ∨ bit a 1=true ∨ cb c 0=true) ∧
  (kind=.B ∨ bit a 1=true ∨ bit a 2=true ∨ cb c 1=true) ∧
  (kind=.B ∨ kind=.C ∨ cb c 0=true ∨ cb c 1=true ∨ cb c 2=true) ∧
  (kind≠.H ∨ cb c 2=true ∨ cb c 3=true ∨ cb c 4=true)
instance (kind : CapKind) (a : Mask) (c : CapMask) : Decidable (CapLegal kind a c) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem cap_bound (kind : CapKind) (a : Mask) (c : CapMask) (h : CapLegal kind a c) :
    capOffset kind+phi a≤capCost c := by
  have hc : ∀ kind a c, CapLegal kind a c → capOffset kind+phi a≤capCost c := by decide +kernel
  exact hc kind a c h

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
#print axioms capped_strip_equality
end Erdos168G1.Strip
