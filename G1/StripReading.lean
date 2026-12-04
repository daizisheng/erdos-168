import G1.StripCaps
import G1.NumericMasks

namespace Erdos168G1.Strip

def readMask (Y : Finset Point) (b : ℕ) : Mask :=
  ⟨encodeMask (fun i : Fin 3 => decide ((i.val,b)∈Y)),encodeMask_lt _⟩

theorem readMask_bit (Y : Finset Point) (b : ℕ) (i : Fin 3) :
    bit (readMask Y b) i.val=decide ((i.val,b)∈Y) := by
  change (encodeMask (fun j : Fin 3 => decide ((j.val,b)∈Y))).testBit i.val = _
  exact encodeMask_bit (fun j : Fin 3 => decide ((j.val,b)∈Y)) i

theorem readMask_legal {D Y : Finset Point} (hY : IsCover D Y) (b : ℕ)
    (ha : (0,b)∈D) (hb : (1,b)∈D) (hc : (2,b)∈D)
    (hd : (0,b+1)∈D) (he : (1,b+1)∈D) :
    Legal (readMask Y b) (readMask Y (b+1)) := by
  have h0 := hY.2 0 b ha hb hd
  have h1 := hY.2 1 b hb hc he
  have hbits : ∀ j : Fin 3, bit (readMask Y b) j.val=decide ((j.val,b)∈Y) := readMask_bit Y b
  have hbits' : ∀ j : Fin 3, bit (readMask Y (b+1)) j.val=decide ((j.val,b+1)∈Y) := readMask_bit Y (b+1)
  unfold Legal
  rw [hbits ⟨0,by decide⟩,hbits ⟨1,by decide⟩,hbits' ⟨0,by decide⟩,
    hbits ⟨2,by decide⟩,hbits' ⟨1,by decide⟩]
  simpa only [decide_eq_true_eq] using And.intro h0 h1

def readRows (Y : Finset Point) (b : ℕ) : ℕ → List Mask
  | 0 => []
  | n+1 => readMask Y b :: readRows Y (b+1) n

theorem readRows_length (Y : Finset Point) (b n : ℕ) : (readRows Y b n).length=n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [readRows,ih]

/-- Every internal transition comes from two ACTUAL corners of the same cover. -/
theorem readRows_legal {D Y : Finset Point} (hY : IsCover D Y) (b n : ℕ)
    (hfull : ∀ i<3, ∀ j, b≤j → j≤b+n → (i,j)∈D) :
    LegalFrom (readMask Y b) (readRows Y (b+1) n) := by
  induction n generalizing b with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_,?_⟩
    · apply readMask_legal hY <;> apply hfull <;> omega
    · apply ih (b+1)
      intro i hi j hj hj'
      exact hfull i hi j (by omega) (by omega)

#print axioms readRows_legal
end Erdos168G1.Strip
