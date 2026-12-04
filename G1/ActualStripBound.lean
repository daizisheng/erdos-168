import G1.StripCardinality

namespace Erdos168G1.Strip

def capExtra : CapKind → ℕ → ℕ
  | .A, 0 => 2 | .A, 1 => 1
  | .B, 0 => 1
  | .C, 0 => 1 | .C, 1 => 1
  | .H212, 0 => 3 | .H212, 1 => 1
  | .H122, 0 => 3 | .H122, 1 => 2
  | .H221, 0 => 4 | .H221, 1 => 2
  | _, _ => 0

def HasStripShape (D : Finset Point) (n : ℕ) (kind : CapKind) : Prop :=
  ∀ a<3, ∀ b, (a,b)∈D ↔ b<n+capExtra kind a

theorem shape_full {D : Finset Point} {n : ℕ} {kind : CapKind}
    (h : HasStripShape D n kind) (a b : ℕ) (ha : a<3) (hb : b<n) : (a,b)∈D :=
  (h a ha b).mpr (by omega)

theorem shape_cap {D : Finset Point} {n : ℕ} {kind : CapKind}
    (h : HasStripShape D n kind) : HasCap D n kind := by
  intro i
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  cases kind <;> fin_cases i <;> simp [capPos,h0,h1,capExtra,capAllowed] <;> decide

theorem shape_tail {D Y : Finset Point} {n : ℕ} {kind : CapKind}
    (hY : Y⊆D) (h : HasStripShape D n kind) : TailExhausted Y n := by
  intro p hp ha hb
  have hx := (h p.1 ha p.2).mp (hY hp)
  have h0 : capExtra kind 0≤4 := by cases kind <;> decide
  have h1 : capExtra kind 1≤2 := by cases kind <;> decide
  have h2 : capExtra kind 2=0 := by cases kind <;> rfl
  obtain hpa | hpa | hpa : p.1=0 ∨ p.1=1 ∨ p.1=2 := by omega
  · rw [hpa] at hx
    obtain hpb | hpb | hpb | hpb : p.2=n ∨ p.2=n+1 ∨ p.2=n+2 ∨ p.2=n+3 := by omega
    · exact ⟨0,Prod.ext (by simpa [capPos] using hpa.symm) (by simpa [capPos] using hpb.symm)⟩
    · exact ⟨2,Prod.ext (by simpa [capPos] using hpa.symm) (by simpa [capPos] using hpb.symm)⟩
    · exact ⟨4,Prod.ext (by simpa [capPos] using hpa.symm) (by simpa [capPos] using hpb.symm)⟩
    · exact ⟨5,Prod.ext (by simpa [capPos] using hpa.symm) (by simpa [capPos] using hpb.symm)⟩
  · rw [hpa] at hx
    obtain hpb | hpb : p.2=n ∨ p.2=n+1 := by omega
    · exact ⟨1,Prod.ext (by simpa [capPos] using hpa.symm) (by simpa [capPos] using hpb.symm)⟩
    · exact ⟨3,Prod.ext (by simpa [capPos] using hpa.symm) (by simpa [capPos] using hpb.symm)⟩
  · rw [hpa,h2] at hx
    omega

theorem cast_pop_sum (w : List Mask) :
    (w.map (fun b => (pop b : ℤ))).sum = (((w.map pop).sum : ℕ) : ℤ) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- The word lower bound is a bound on the SAME original cover, including its cap. -/
theorem actual_capped_strip_lower {D Y : Finset Point} (hY : IsCover D Y)
    {n : ℕ} (hn : 0<n) {kind : CapKind} (hshape : HasStripShape D n kind) :
    n+capOffset kind ≤ (Y.filter (fun p => p.1<3)).card := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have hr := readRows_legal hY 0 m (by
    intro i hi j hj hj'
    exact shape_full hshape i j hi (by omega))
  have hc := cap_legal_read hY (m+1) (by omega) kind (shape_cap hshape) (by
    intro i hi
    exact shape_full hshape i m hi (by omega))
  simp only [Nat.add_sub_cancel] at hc
  have hl := capped_strip_lower (readMask Y 0) (readRows Y 1 m) kind
    (readCap Y (m+1)) hr (by simpa only [last_readRows,Nat.zero_add] using hc)
  rw [readRows_length,cast_pop_sum] at hl
  have hs := strip_card Y (m+1) (shape_tail hY.1 hshape)
  simp only [readRows,List.map_cons,List.sum_cons,Nat.zero_add] at hs
  omega

theorem actual_capped_strip_equality {D Y : Finset Point} (hY : IsCover D Y)
    (m : ℕ) (kind : CapKind) (hshape : HasStripShape D (m+1) kind)
    (heq : (Y.filter (fun p => p.1<3)).card=m+1+capOffset kind) :
    pop (readMask Y 0)+phi (readMask Y 0)=1 ∧
    ZeroFrom (readMask Y 0) (readRows Y 1 m) ∧
    capCost (readCap Y (m+1))=capOffset kind+phi (readMask Y m) := by
  have hr := readRows_legal hY 0 m (by
    intro i hi j hj hj'
    exact shape_full hshape i j hi (by omega))
  have hc := cap_legal_read hY (m+1) (by omega) kind (shape_cap hshape) (by
    intro i hi
    exact shape_full hshape i m hi (by omega))
  simp only [Nat.add_sub_cancel] at hc
  have hs := strip_card Y (m+1) (shape_tail hY.1 hshape)
  simp only [readRows,List.map_cons,List.sum_cons,Nat.zero_add] at hs
  have hh := capped_strip_equality (readMask Y 0) (readRows Y 1 m) kind
    (readCap Y (m+1)) hr (by simpa only [last_readRows,Nat.zero_add] using hc) (by
      rw [readRows_length,cast_pop_sum]
      omega)
  simpa only [last_readRows,Nat.zero_add] using hh

#print axioms actual_capped_strip_lower
#print axioms actual_capped_strip_equality
end Erdos168G1.Strip
