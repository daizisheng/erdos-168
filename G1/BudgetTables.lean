import G1.BottomColour

/-! Universal arithmetic in paper §§4–5. Parameters are arbitrary natural
numbers, not bounded test cases. Geometry supplying these budgets is separate. -/
namespace Erdos168G1.Budgets

def max3 (a b c : ℤ) : ℤ := max a (max b c)

theorem max3_cases (a b c : ℤ) : max3 a b c = a ∨ max3 a b c = b ∨ max3 a b c = c := by
  unfold max3
  by_cases hab : a ≤ max b c
  · rw [max_eq_right hab]
    by_cases hbc : b ≤ c
    · exact Or.inr (Or.inr (max_eq_right hbc))
    · exact Or.inr (Or.inl (max_eq_left (by omega)))
  · exact Or.inl (max_eq_left (by omega))

def VB (k l mid r D1 D2 : ℤ) : Prop :=
  r ≤ l ∧ l ≤ D1-1 ∧ k-D2+1 ≤ r ∧ l+mid+r = k

theorem vertical_B0 (v d0 d1 d2 l mid r : ℕ)
    (h : VB (3*v) l mid r
      (max3 (v+1-d0) (v-d1) (v-d2))
      (max3 (2*v+1-d0) (2*v-d1) (2*v-d2))) :
    d0 = 0 ∧ l = v ∧ mid = v ∧ r = v := by
  obtain ⟨hr,hl,hr',hs⟩ := h
  rcases max3_cases (v+1-d0) (v-d1) (v-d2) with h1 | h1 | h1 <;>
  rcases max3_cases (2*v+1-d0) (2*v-d1) (2*v-d2) with h2 | h2 | h2 <;> omega

theorem vertical_B1 (v d0 d1 d2 l mid r : ℕ)
    (h : VB (3*v+1) l mid r
      (max3 (v+1-d0) (v-d1) (v+1-d2))
      (max3 (2*v+1-d0) (2*v+1-d1) (2*v+1-d2))) : False := by
  obtain ⟨hr,hl,hr',hs⟩ := h
  rcases max3_cases (v+1-d0) (v-d1) (v+1-d2) with h1 | h1 | h1 <;>
  rcases max3_cases (2*v+1-d0) (2*v+1-d1) (2*v+1-d2) with h2 | h2 | h2 <;> omega

theorem vertical_B2 (v d0 d1 d2 l mid r : ℕ)
    (h : VB (3*v+2) l mid r
      (max3 (v+1-d0) (v+1-d1) (v+1-d2))
      (max3 (2*v+2-d0) (2*v+2-d1) (2*v+1-d2))) : False := by
  obtain ⟨hr,hl,hr',hs⟩ := h
  rcases max3_cases (v+1-d0) (v+1-d1) (v+1-d2) with h1 | h1 | h1 <;>
  rcases max3_cases (2*v+2-d0) (2*v+2-d1) (2*v+1-d2) with h2 | h2 | h2 <;> omega

theorem vertical_C0 (v d0 d1 d2 l mid r : ℕ)
    (h : VB (3*v) l mid r
      (max3 (v+1-d0) (v-d1) (v-d2))
      (max3 (2*v+1-d0) (2*v+1-d1) (2*v-d2))) :
    d0 = 0 ∧ l = v ∧ mid = v ∧ r = v := by
  obtain ⟨hr,hl,hr',hs⟩ := h
  rcases max3_cases (v+1-d0) (v-d1) (v-d2) with h1 | h1 | h1 <;>
  rcases max3_cases (2*v+1-d0) (2*v+1-d1) (2*v-d2) with h2 | h2 | h2 <;> omega

theorem vertical_C1 (v d0 d1 d2 l mid r : ℕ)
    (h : VB (3*v+1) l mid r
      (max3 (v+1-d0) (v-d1) (v+1-d2))
      (max3 (2*v+2-d0) (2*v+1-d1) (2*v+1-d2))) :
    d0 = 0 ∧ l = v ∧ mid = v+1 ∧ r = v := by
  obtain ⟨hr,hl,hr',hs⟩ := h
  rcases max3_cases (v+1-d0) (v-d1) (v+1-d2) with h1 | h1 | h1 <;>
  rcases max3_cases (2*v+2-d0) (2*v+1-d1) (2*v+1-d2) with h2 | h2 | h2 <;> omega

theorem vertical_C2 (v d0 d1 d2 l mid r : ℕ)
    (h : VB (3*v+2) l mid r
      (max3 (v+1-d0) (v+1-d1) (v+1-d2))
      (max3 (2*v+2-d0) (2*v+2-d1) (2*v+2-d2))) : False := by
  obtain ⟨hr,hl,hr',hs⟩ := h
  rcases max3_cases (v+1-d0) (v+1-d1) (v+1-d2) with h1 | h1 | h1 <;>
  rcases max3_cases (2*v+2-d0) (2*v+2-d1) (2*v+2-d2) with h2 | h2 | h2 <;> omega

def HB (n X Y Z E1 E2 : ℤ) : Prop :=
  X ≤ E1-1 ∧ X+Y ≤ E2-1 ∧ n+2-E2 ≤ Z ∧ X+Y+Z=n+1

theorem head122_j0 (q d0 d1 d2 X Y Z : ℕ)
    (hz : Z < X)
    (h : HB (3*q) X Y Z
      (max3 (q+1-d0) (q+1-d1) (q+1-d2))
      (max3 (2*q+2-d0) (2*q+1-d1) (2*q+2-d2))) : False := by
  obtain ⟨hX,hXY,hZ,hs⟩ := h
  rcases max3_cases (q+1-d0) (q+1-d1) (q+1-d2) with h1 | h1 | h1 <;>
  rcases max3_cases (2*q+2-d0) (2*q+1-d1) (2*q+2-d2) with h2 | h2 | h2 <;> omega

theorem head122_j1 (q d0 d1 d2 X Y Z : ℕ)
    (hz : Z < X)
    (h : HB (3*q+1) X Y Z
      (max3 (q+2-d0) (q+1-d1) (q+1-d2))
      (max3 (2*q+3-d0) (2*q+2-d1) (2*q+2-d2))) :
    X=q+1 ∧ Y=q+1 ∧ Z=q := by
  obtain ⟨hX,hXY,hZ,hs⟩ := h
  rcases max3_cases (q+2-d0) (q+1-d1) (q+1-d2) with h1 | h1 | h1 <;>
  rcases max3_cases (2*q+3-d0) (2*q+2-d1) (2*q+2-d2) with h2 | h2 | h2 <;> omega

theorem head122_j2 (q d0 d1 d2 X Y Z : ℕ)
    (hz : Z < X)
    (h : HB (3*q+2) X Y Z
      (max3 (q+2-d0) (q+2-d1) (q+1-d2))
      (max3 (2*q+3-d0) (2*q+3-d1) (2*q+3-d2))) : False := by
  obtain ⟨hX,hXY,hZ,hs⟩ := h
  rcases max3_cases (q+2-d0) (q+2-d1) (q+1-d2) with h1 | h1 | h1 <;>
  rcases max3_cases (2*q+3-d0) (2*q+3-d1) (2*q+3-d2) with h2 | h2 | h2 <;> omega

#print axioms vertical_B0
#print axioms vertical_C1
#print axioms head122_j1
end Erdos168G1.Budgets
