import G1.StripReading

namespace Erdos168G1.Strip

def capPos (n : ℕ) : ℕ → Point
  | 0 => (0,n) | 1 => (1,n) | 2 => (0,n+1)
  | 3 => (1,n+1) | 4 => (0,n+2) | _ => (0,n+3)

def readCap (Y : Finset Point) (n : ℕ) : CapMask :=
  ⟨encodeMask (fun i : Fin 6 => decide (capPos n i.val∈Y)),encodeMask_lt _⟩

theorem readCap_bit (Y : Finset Point) (n : ℕ) (i : Fin 6) :
    cb (readCap Y n) i.val=decide (capPos n i.val∈Y) := by
  change (encodeMask (fun j : Fin 6 => decide (capPos n j.val∈Y))).testBit i.val = _
  exact encodeMask_bit (fun j : Fin 6 => decide (capPos n j.val∈Y)) i

def HasCap (D : Finset Point) (n : ℕ) (kind : CapKind) : Prop :=
  ∀ i : Fin 6, capPos n i.val∈D ↔ (capAllowed kind).testBit i.val=true

theorem readCap_allowed {D Y : Finset Point} (hY : Y⊆D) (n : ℕ) (kind : CapKind)
    (hcap : HasCap D n kind) : (readCap Y n).val &&& capAllowed kind = (readCap Y n).val := by
  have htest : ∀ c : CapMask, ∀ kind,
      (∀ i : Fin 6, cb c i.val=true → (capAllowed kind).testBit i.val=true) →
      c.val &&& capAllowed kind=c.val := by decide +kernel
  apply htest
  intro i hi
  rw [readCap_bit] at hi
  exact (hcap i).mp (hY (of_decide_eq_true hi))

theorem cap_legal_read {D Y : Finset Point} (hY : IsCover D Y) (n : ℕ) (hn : 0<n)
    (kind : CapKind) (hcap : HasCap D n kind)
    (hfull : ∀ i<3, (i,n-1)∈D) :
    CapLegal kind (readMask Y (n-1)) (readCap Y n) := by
  have hnr : n-1+1=n := by omega
  have hr (i : Fin 3) := readMask_bit Y (n-1) i
  have hc (i : Fin 6) := readCap_bit Y n i
  have hp (i : Fin 6) (hi : (capAllowed kind).testBit i.val=true) : capPos n i.val∈D :=
    (hcap i).mpr hi
  have hp0 : (0,n)∈D := by simpa only [capPos] using hp ⟨0,by decide⟩ (by cases kind <;> decide)
  refine ⟨readCap_allowed hY.1 n kind hcap,?_,?_,?_,?_⟩
  · have hh := hY.2 0 (n-1) (hfull 0 (by decide)) (hfull 1 (by decide)) (by simpa only [hnr] using hp0)
    rw [hr ⟨0,by decide⟩,hr ⟨1,by decide⟩,hc ⟨0,by decide⟩]
    simpa only [capPos,decide_eq_true_eq,Nat.zero_add,hnr] using hh
  · by_cases hk : kind=.B
    · exact Or.inl hk
    · have hp1 : (1,n)∈D := by simpa only [capPos] using hp ⟨1,by decide⟩ (by cases kind <;> simp_all [capAllowed] <;> decide)
      have hh := hY.2 1 (n-1) (hfull 1 (by decide)) (hfull 2 (by decide)) (by simpa only [hnr] using hp1)
      right
      rw [hr ⟨1,by decide⟩,hr ⟨2,by decide⟩,hc ⟨1,by decide⟩]
      simpa only [capPos,decide_eq_true_eq,Nat.reduceAdd,hnr] using hh
  · by_cases hk : kind=.B ∨ kind=.C
    · rcases hk with hk | hk
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
    · have hp1 : (1,n)∈D := by simpa only [capPos] using hp ⟨1,by decide⟩ (by cases kind <;> simp_all [capAllowed] <;> decide)
      have hp2 : (0,n+1)∈D := by simpa only [capPos] using hp ⟨2,by decide⟩ (by cases kind <;> simp_all [capAllowed] <;> decide)
      have hh := hY.2 0 n hp0 hp1 hp2
      right; right
      rw [hc ⟨0,by decide⟩,hc ⟨1,by decide⟩,hc ⟨2,by decide⟩]
      simpa only [capPos,decide_eq_true_eq,Nat.zero_add] using hh
  · by_cases hk : kind=.H122 ∨ kind=.H221
    · have hp2 : (0,n+1)∈D := by simpa only [capPos] using hp ⟨2,by decide⟩ (by rcases hk with rfl | rfl <;> decide)
      have hp3 : (1,n+1)∈D := by simpa only [capPos] using hp ⟨3,by decide⟩ (by rcases hk with rfl | rfl <;> decide)
      have hp4 : (0,n+2)∈D := by simpa only [capPos] using hp ⟨4,by decide⟩ (by rcases hk with rfl | rfl <;> decide)
      have hh := hY.2 0 (n+1) hp2 hp3 (by simpa only [Nat.add_assoc] using hp4)
      right
      rw [hc ⟨2,by decide⟩,hc ⟨3,by decide⟩,hc ⟨4,by decide⟩]
      simpa only [capPos,decide_eq_true_eq,Nat.zero_add,Nat.add_assoc] using hh
    · left
      exact ⟨fun he => hk (Or.inl he),fun he => hk (Or.inr he)⟩

#print axioms cap_legal_read
end Erdos168G1.Strip
