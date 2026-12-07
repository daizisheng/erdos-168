import G1.BottomColour

/-! Universal arithmetic in paper §§4–5. Parameters are arbitrary natural
numbers, not bounded test cases. Geometry supplying these budgets is separate. -/
namespace Erdos168G1.Budgets

def max3 (a b c : ℤ) : ℤ := max a (max b c)

def VB (k l mid r D1 D2 : ℤ) : Prop :=
  r ≤ l ∧ l ≤ D1-1 ∧ k-D2+1 ≤ r ∧ l+mid+r = k

def HB (n X Y Z E1 E2 : ℤ) : Prop :=
  X ≤ E1-1 ∧ X+Y ≤ E2-1 ∧ n+2-E2 ≤ Z ∧ X+Y+Z=n+1

end Erdos168G1.Budgets
