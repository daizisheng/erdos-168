import G1.BudgetTables

namespace Erdos168G1.Budgets

theorem head212_j0_eps0 (q d1 d2 X Y Z : ℕ)
    (hz : Z ≤ X) (hx : X ≤ Y+1)
    (h : HB (3*q) X Y Z
      (max3 (q+1) (q+1-d1) (q-d2))
      (max3 (2*q+2) (2*q+1-d1) (2*q+1-d2))) :
    X=q ∧ Y=q+1 ∧ Z=q := by
  obtain ⟨hX,hXY,hZ,hs⟩ := h
  rcases max3_cases (q+1) (q+1-d1) (q-d2) with h1 | h1 | h1 <;>
  rcases max3_cases (2*q+2) (2*q+1-d1) (2*q+1-d2) with h2 | h2 | h2 <;> omega

theorem head212_j0_eps1 (q d1 d2 X Y Z : ℕ)
    (hz : Z ≤ X) (hx : X ≤ Y+1)
    (h : HB (3*q) X Y Z
      (max3 (q+2) (q+1-d1) (q-d2))
      (max3 (2*q+2) (2*q+1-d1) (2*q+1-d2))) :
    (X=q ∧ Y=q+1 ∧ Z=q) ∨ (X=q+1 ∧ Y=q ∧ Z=q) := by
  obtain ⟨hX,hXY,hZ,hs⟩ := h
  rcases max3_cases (q+2) (q+1-d1) (q-d2) with h1 | h1 | h1 <;>
  rcases max3_cases (2*q+2) (2*q+1-d1) (2*q+1-d2) with h2 | h2 | h2 <;> omega

theorem head212_j1_eps0 (q d1 d2 X Y Z : ℕ)
    (hz : Z ≤ X)
    (h : HB (3*q+1) X Y Z
      (max3 (q+1) (q+1-d1) (q+1-d2))
      (max3 (2*q+2) (2*q+2-d1) (2*q+2-d2))) : False := by
  obtain ⟨hX,hXY,hZ,hs⟩ := h
  rcases max3_cases (q+1) (q+1-d1) (q+1-d2) with h1 | h1 | h1 <;>
  rcases max3_cases (2*q+2) (2*q+2-d1) (2*q+2-d2) with h2 | h2 | h2 <;> omega

theorem head212_j1_eps1 (q d1 d2 X Y Z : ℕ)
    (hz : Z ≤ X)
    (h : HB (3*q+1) X Y Z
      (max3 (q+1) (q+2-d1) (q+1-d2))
      (max3 (2*q+2) (2*q+2-d1) (2*q+2-d2))) :
    X=q+1 ∧ Y=q ∧ Z=q+1 := by
  obtain ⟨hX,hXY,hZ,hs⟩ := h
  rcases max3_cases (q+1) (q+2-d1) (q+1-d2) with h1 | h1 | h1 <;>
  rcases max3_cases (2*q+2) (2*q+2-d1) (2*q+2-d2) with h2 | h2 | h2 <;> omega

theorem head212_j2 (q d1 d2 X Y Z eps : ℕ)
    (heps : eps ≤ 1) (hz : Z ≤ X)
    (h : HB (3*q+2) X Y Z
      (max3 (q+2) (q+1-d1) (q+1+eps-d2))
      (max3 (2*q+3) (2*q+2-d1) (2*q+3-d2))) :
    X=q+1 ∧ Y=q+1 ∧ Z=q+1 := by
  obtain ⟨hX,hXY,hZ,hs⟩ := h
  rcases max3_cases (q+2) (q+1-d1) (q+1+eps-d2) with h1 | h1 | h1 <;>
  rcases max3_cases (2*q+3) (2*q+2-d1) (2*q+3-d2) with h2 | h2 | h2 <;> omega

theorem row3_j0_eps1 (q d1 d2 b : ℕ)
    (h : (b : ℤ) ≤ max3 q (q-1-d1) (q-1-d2)-1) : b+1≤q := by
  rcases max3_cases q (q-1-d1) (q-1-d2) with he | he | he <;> omega

theorem row3_j0_eps0 (q d1 d2 b : ℕ)
    (h : (b : ℤ) ≤ max3 q (q-d1) (q-1-d2)-1) : b+1≤q := by
  rcases max3_cases q (q-d1) (q-1-d2) with he | he | he <;> omega

theorem row3_j2_eps1 (q d1 d2 b : ℕ)
    (h : (b : ℤ) ≤ max3 q (q-d1) (q-d2)-1) : b+1≤q := by
  rcases max3_cases q (q-d1) (q-d2) with he | he | he <;> omega

theorem row3_j2_eps0 (q d1 d2 b : ℕ)
    (h : (b : ℤ) ≤ max3 (q+1) (q-d1) (q-d2)-1) : b≤q := by
  rcases max3_cases (q+1) (q-d1) (q-d2) with he | he | he <;> omega

#print axioms head212_j0_eps1
#print axioms head212_j2
end Erdos168G1.Budgets
