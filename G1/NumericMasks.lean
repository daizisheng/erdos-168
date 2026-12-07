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

theorem maskCost_sum {h : ℕ} (s : ColumnMask h) :
    maskCost s = ∑ b : Fin h, if s b = true then 1 else 0 := by
  unfold maskCost
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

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

end Erdos168G1
