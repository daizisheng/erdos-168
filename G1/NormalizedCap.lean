import G1.StripCaps

namespace Erdos168G1.Strip

def repairCap (a : Mask) (c : CapMask) : CapMask :=
  if a=0 then ⟨c.val/2*2,by have := c.isLt; omega⟩ else c

def capColumn (c : CapMask) (i : Fin 3) : ℕ :=
  if i.val=0 then capFirst c else if i.val=1 then capSecond c else 0

theorem repair_cap_legal (kind : CapKind) (a : Mask) (c : CapMask)
    (ha : Small a) (hc : CapLegal kind a c) (he : capCost c=capOffset kind+phi a) :
    CapLegal kind (normalizeMask a) (repairCap a c) := by
  have ht : ∀ kind a c, Small a → CapLegal kind a c → capCost c=capOffset kind+phi a →
      CapLegal kind (normalizeMask a) (repairCap a c) := by decide +kernel
  exact ht kind a c ha hc he

theorem repair_cap_cost (kind : CapKind) (a : Mask) (c : CapMask)
    (ha : Small a) (hc : CapLegal kind a c) (he : capCost c=capOffset kind+phi a) :
    capCost (repairCap a c)=capOffset kind := by
  have ht : ∀ kind a c, Small a → CapLegal kind a c → capCost c=capOffset kind+phi a →
      capCost (repairCap a c)=capOffset kind := by decide +kernel
  exact ht kind a c ha hc he

theorem repair_cap_column (kind : CapKind) (a : Mask) (c : CapMask)
    (ha : Small a) (hc : CapLegal kind a c) (he : capCost c=capOffset kind+phi a) (i : Fin 3) :
    (capColumn (repairCap a c) i : ℤ)+(if i.val=0 then (phi a : ℤ) else 0)=capColumn c i := by
  have ht : ∀ kind a c, Small a → CapLegal kind a c → capCost c=capOffset kind+phi a →
      ∀ i : Fin 3, (capColumn (repairCap a c) i : ℤ)+(if i.val=0 then (phi a : ℤ) else 0)=capColumn c i := by
    decide +kernel
  exact ht kind a c ha hc he i

theorem small_last (a : Mask) (bs : List Mask) (ha : Small a) (h : ZeroFrom a bs) :
    Small (lastFrom a bs) := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b bs ih => exact ih b (zero_step_small a b ha h.1) h.2

/-- Normalization and terminal repair preserve the THREE ORIGINAL populations,
not just total cost. The outside boundary bit remains pointwise unchanged. -/
theorem normalization_with_cap_columns (a : Mask) (bs : List Mask) (kind : CapKind) (c : CapMask)
    (hf : pop a+phi a=1) (hz : ZeroFrom a bs)
    (hc : CapLegal kind (lastFrom a bs) c)
    (he : capCost c=capOffset kind+phi (lastFrom a bs)) (i : Fin 3) :
    columnSum ((a::bs).map normalizeMask) i + capColumn (repairCap (lastFrom a bs) c) i =
    columnSum (a::bs) i + capColumn c i := by
  have hw := normalized_column_sum a bs hf hz i
  have ht := repair_cap_column kind (lastFrom a bs) c
    (small_last a bs (initial_zero_small a hf) hz) hc he i
  omega

theorem normalized_cap_B (a : Mask) (c : CapMask) (ha : Small a)
    (hc : CapLegal .B a c) (he : capCost c=phi a) :
    asLetter a=Words.Letter.L ∨ asLetter a=Words.Letter.M := by
  have ht : ∀ a c, Small a → CapLegal .B a c → capCost c=phi a →
      asLetter a=Words.Letter.L ∨ asLetter a=Words.Letter.M := by decide +kernel
  exact ht a c ha hc he

theorem normalized_cap_C (a : Mask) (c : CapMask) (ha : Small a)
    (hc : CapLegal .C a c) (he : capCost c=phi a) : asLetter a=Words.Letter.M := by
  have ht : ∀ a c, Small a → CapLegal .C a c → capCost c=phi a →
      asLetter a=Words.Letter.M := by decide +kernel
  exact ht a c ha hc he

theorem normalized_cap_double (kind : CapKind) (hk : kind=.H122 ∨ kind=.H221)
    (a : Mask) (c : CapMask) (ha : Small a) (hc : CapLegal kind a c)
    (he : capCost c=1+phi a) : asLetter a=Words.Letter.M ∧ c=4 := by
  have ht : ∀ kind a c, (kind=.H122 ∨ kind=.H221) → Small a → CapLegal kind a c →
      capCost c=1+phi a → asLetter a=Words.Letter.M ∧ c=4 := by decide +kernel
  exact ht kind a c hk ha hc he

#print axioms normalization_with_cap_columns
#print axioms normalized_cap_double
end Erdos168G1.Strip
