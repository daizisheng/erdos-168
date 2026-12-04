import G1.PotentialTree
import Mathlib.Algebra.BigOperators.Fin

namespace Erdos168G1
open scoped BigOperators

def encodeMask : {h : ℕ} → ColumnMask h → ℕ
  | 0, _ => 0
  | _+1, s => (s 0).toNat + 2*encodeMask (Fin.tail s)

def decodeMask (h m : ℕ) : ColumnMask h := fun b => m.testBit b.val

theorem encodeMask_lt {h : ℕ} (s : ColumnMask h) : encodeMask s < 2^h := by
  induction h with
  | zero => simp [encodeMask]
  | succ h ih =>
    have hi := ih (Fin.tail s)
    simp only [encodeMask,Nat.pow_succ]
    cases hb : s 0 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem encodeMask_bit {h : ℕ} (s : ColumnMask h) (i : Fin h) :
    (encodeMask s).testBit i.val = s i := by
  induction h with
  | zero => exact Fin.elim0 i
  | succ h ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [encodeMask,Fin.val_zero,Nat.testBit_zero]
      cases hb : s 0 <;> simp [Nat.add_mod,Nat.mul_mod]
    · have hd : encodeMask s / 2 = encodeMask (Fin.tail s) := by
        simp only [encodeMask]
        cases hb : s 0 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
      simp only [Fin.val_succ,Nat.testBit_succ,hd]
      exact ih (Fin.tail s) j

theorem decode_encode {h : ℕ} (s : ColumnMask h) : decodeMask h (encodeMask s) = s := by
  funext i
  exact encodeMask_bit s i

theorem decode_tail (h m : ℕ) : Fin.tail (decodeMask (h+1) m) = decodeMask h (m/2) := by
  funext i
  exact Nat.testBit_succ m i.val

def costNum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, m => (if m%2=1 then 1 else 0) + costNum h (m/2)

theorem maskCost_sum {h : ℕ} (s : ColumnMask h) :
    maskCost s = ∑ b : Fin h, if s b = true then 1 else 0 := by
  unfold maskCost
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

theorem costNum_eq (h m : ℕ) : costNum h m = maskCost (decodeMask h m) := by
  induction h generalizing m with
  | zero => simp [costNum,maskCost_sum]
  | succ h ih =>
    rw [costNum,maskCost_sum,Fin.sum_univ_succ]
    simp only [decodeMask,Fin.val_zero,Nat.testBit_zero,decide_eq_true_eq]
    rw [ih,maskCost_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [decodeMask,Fin.val_succ,Nat.testBit_succ]
    rfl

def legalNum (h k l r : ℕ) : Bool :=
  (List.range (min k (h-1))).all (fun b =>
    l.testBit b || l.testBit (b+1) || r.testBit b)

theorem legalNum_eq (h k l r : ℕ) :
    legalNum h k l r = true ↔ ColumnLegal (decodeMask h l) (decodeMask k r) := by
  simp only [legalNum,List.all_eq_true,List.mem_range,Bool.or_eq_true]
  constructor
  · intro hc b hb
    have hx : b.val < min k (h-1) := by omega
    have hv := hc b.val hx
    simpa only [decodeMask,or_assoc] using hv
  · intro hc b hb
    have hk : b < k := by omega
    have hh : b+1 < h := by omega
    have hv := hc ⟨b,hk⟩ hh
    simpa only [decodeMask,or_assoc] using hv

def PotentialTree.evalNum : {h : ℕ} → PotentialTree h → ℕ → ℕ
  | 0, .leaf v, _ => v
  | _+1, .branch l r, m => if m%2=1 then r.evalNum (m/2) else l.evalNum (m/2)

theorem PotentialTree.evalNum_eq {h : ℕ} (tr : PotentialTree h) (m : ℕ) :
    tr.evalNum m = tr.eval (decodeMask h m) := by
  induction tr generalizing m with
  | leaf v => rfl
  | branch l r ihl ihr =>
    simp only [PotentialTree.evalNum,PotentialTree.eval,decodeMask,
      Nat.testBit_zero,Fin.val_zero,decide_eq_true_eq]
    split_ifs with hc
    · rw [ihr]; congr 1; exact (decode_tail _ _).symm
    · rw [ihl]; congr 1; exact (decode_tail _ _).symm

def checkNums : ℕ → (ℕ → Bool) → Bool
  | 0, p => p 0
  | h+1, p => checkNums h p && checkNums h (fun n => p (n+2^h))

theorem checkNums_sound (h : ℕ) (p : ℕ → Bool) (hc : checkNums h p=true) :
    ∀ n, n<2^h → p n=true := by
  induction h generalizing p with
  | zero =>
    intro n hn
    have hn0 : n=0 := by norm_num at hn; omega
    subst n
    exact hc
  | succ h ih =>
    have hs : checkNums h p=true ∧ checkNums h (fun n => p (n+2^h))=true := by
      simpa only [checkNums,Bool.and_eq_true] using hc
    intro n hn
    by_cases hl : n<2^h
    · exact ih p hs.1 n hl
    · have hrem : n-2^h < 2^h := by simp only [Nat.pow_succ] at hn; omega
      have hv := ih (fun n => p (n+2^h)) hs.2 (n-2^h) hrem
      simpa only [Nat.sub_add_cancel (show 2^h ≤ n by omega)] using hv

theorem numeric_initial_sound {h : ℕ} (P : ℕ → ℕ)
    (hc : checkNums h (fun s => decide (P s ≤ costNum h s))=true) :
    ∀ s : ColumnMask h, P (encodeMask s) ≤ maskCost s := by
  intro s
  have hv := of_decide_eq_true (checkNums_sound h _ hc _ (encodeMask_lt s))
  simpa only [costNum_eq,decode_encode] using hv

theorem numeric_step_sound {h k : ℕ} (P Q : ℕ → ℕ)
    (hc : checkNums h (fun s => checkNums k (fun t =>
      !legalNum h k s t || decide (Q t ≤ P s + costNum k t)))=true) :
    ∀ s : ColumnMask h, ∀ t : ColumnMask k, ColumnLegal s t →
      Q (encodeMask t) ≤ P (encodeMask s) + maskCost t := by
  intro s t hl
  have hv := checkNums_sound k _ (checkNums_sound h _ hc _ (encodeMask_lt s)) _ (encodeMask_lt t)
  have hlegal : legalNum h k (encodeMask s) (encodeMask t)=true := by
    rw [legalNum_eq,decode_encode,decode_encode]
    exact hl
  simp only [hlegal,Bool.not_true,Bool.false_or,decide_eq_true_eq] at hv
  simpa only [costNum_eq,decode_encode] using hv

theorem numeric_terminal_sound {h bound : ℕ} (P : ℕ → ℕ)
    (hc : checkNums h (fun s => decide (bound ≤ P s))=true) :
    ∀ s : ColumnMask h, bound ≤ P (encodeMask s) := by
  intro s
  exact of_decide_eq_true (checkNums_sound h _ hc _ (encodeMask_lt s))

#print axioms numeric_step_sound
end Erdos168G1
