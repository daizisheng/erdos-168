import G1.CubeCertificate

namespace Erdos168G1

inductive SignedTree : ℕ → Type
  | leaf (value : ℤ) : SignedTree 0
  | branch {h : ℕ} (zero one : SignedTree h) : SignedTree (h+1)

def SignedTree.eval : {h : ℕ} → SignedTree h → ColumnMask h → ℤ
  | 0, .leaf v, _ => v
  | _+1, .branch l r, s => if s 0 then r.eval (Fin.tail s) else l.eval (Fin.tail s)

def PotentialTree.balance : {h : ℕ} → PotentialTree h → ℕ → SignedTree h
  | 0, .leaf v, c => .leaf ((v : ℤ)-c)
  | _+1, .branch l r, c => .branch (l.balance c) (r.balance (c+1))

theorem maskCost_cons {h : ℕ} (b : Bool) (s : ColumnMask h) :
    maskCost (Fin.cons b s) = b.toNat+maskCost s := by
  rw [maskCost_sum,Fin.sum_univ_succ,maskCost_sum]
  cases b <;> simp

theorem PotentialTree.balance_eval {h : ℕ} (tr : PotentialTree h) (c : ℕ) (s : ColumnMask h) :
    (tr.balance c).eval s = (tr.eval s : ℤ)-c-maskCost s := by
  induction tr generalizing c with
  | leaf v => simp [balance,SignedTree.eval,eval,maskCost]
  | branch l r ihl ihr =>
    rw [← Fin.cons_self_tail s]
    cases hb : s 0 <;>
      simp only [balance,SignedTree.eval,eval,Fin.cons_zero,Fin.tail_cons,
        Bool.false_eq_true,ite_false,ite_true,maskCost_cons,Bool.toNat_false,Bool.toNat_true]
    · rw [ihl]; omega
    · rw [ihr]; push_cast; omega

def SignedTree.leCheck : {h : ℕ} → SignedTree h → SignedTree h → Bool
  | 0, .leaf a, .leaf b => decide (a≤b)
  | _+1, .branch a b, .branch c d => a.leCheck c && b.leCheck d

theorem SignedTree.leCheck_sound {h : ℕ} (a b : SignedTree h) (hc : a.leCheck b=true) :
    ∀ s, a.eval s ≤ b.eval s := by
  induction a with
  | leaf a => cases b; exact fun _ => of_decide_eq_true hc
  | branch a b iha ihb =>
    cases b with
    | branch c d =>
      have hs := Bool.and_eq_true_iff.mp hc
      intro s
      cases hb : s 0 <;> simp only [eval,hb,ite_true,Bool.false_eq_true,ite_false]
      · exact iha c hs.1 _
      · exact ihb d hs.2 _

def SignedTree.antitoneCheck : {h : ℕ} → SignedTree h → Bool
  | 0, .leaf _ => true
  | _+1, .branch l r => l.antitoneCheck && r.antitoneCheck && r.leCheck l

theorem SignedTree.antitone_sound {h : ℕ} (tr : SignedTree h) (hc : tr.antitoneCheck=true) :
    ∀ s t, MaskLE s t → tr.eval t ≤ tr.eval s := by
  induction tr with
  | leaf v => intro s t hst; rfl
  | branch l r ihl ihr =>
    have hs := Bool.and_eq_true_iff.mp hc
    have hs' := Bool.and_eq_true_iff.mp hs.1
    intro s t hst
    have ht : MaskLE (Fin.tail s) (Fin.tail t) := fun i hi => hst i.succ hi
    have h0 := hst 0
    cases ha : s 0 <;> cases hb : t 0
    · simpa only [eval,ha,hb,Bool.false_eq_true,ite_false] using ihl hs'.1 _ _ ht
    · have hle := r.leCheck_sound l hs.2 (Fin.tail t)
      have hlt := ihl hs'.1 _ _ ht
      simpa only [eval,ha,hb,Bool.false_eq_true,ite_false,ite_true] using hle.trans hlt
    · simp_all
    · simpa only [eval,ha,hb,ite_true] using ihr hs'.2 _ _ ht

def SignedTree.requiredTail : (h : ℕ) → {k : ℕ} → Bool → SignedTree k → SignedTree h
  | 0, _, _, tr => .leaf (tr.eval (fun _ => false))
  | h+1, 0, _, .leaf v => .branch (requiredTail h false (.leaf v)) (requiredTail h true (.leaf v))
  | h+1, k+1, b, .branch l r =>
      .branch (requiredTail h false (if b then l else r)) (requiredTail h true l)

theorem required_zero {k : ℕ} (b : Bool) :
    requiredMask (k:=k) (Fin.cons b (Fin.elim0 : ColumnMask 0)) = fun _ => false := by
  funext i
  simp [requiredMask]

theorem required_cons {h k : ℕ} (b c : Bool) (s : ColumnMask h) :
    requiredMask (k:=k+1) (Fin.cons b (Fin.cons c s)) =
      Fin.cons (!(b || c)) (requiredMask (k:=k) (Fin.cons c s)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [requiredMask]
  · simp only [requiredMask,Fin.cons_succ,Fin.val_succ]
    split_ifs <;> try omega
    · rfl
    · rfl

theorem SignedTree.requiredTail_eval (h : ℕ) {k : ℕ} (tr : SignedTree k)
    (b : Bool) (s : ColumnMask h) :
    (tr.requiredTail h b).eval s = tr.eval (requiredMask (Fin.cons b s)) := by
  induction h generalizing k b with
  | zero =>
    have he : s=Fin.elim0 := by funext i; exact Fin.elim0 i
    subst s
    simp only [requiredTail,eval,required_zero]
  | succ h ih =>
    rw [← Fin.cons_self_tail s]
    cases tr with
    | leaf v => cases hb : s 0 <;> simp [requiredTail,eval,ih]
    | branch l r =>
      rw [required_cons]
      cases b <;> cases hb : s 0 <;> simp [requiredTail,eval,ih]

def SignedTree.requiredCompose : (h : ℕ) → {k : ℕ} → SignedTree k → SignedTree h
  | 0, _, tr => .leaf (tr.eval (fun _ => false))
  | h+1, _, tr => .branch (tr.requiredTail h false) (tr.requiredTail h true)

theorem SignedTree.requiredCompose_eval (h : ℕ) {k : ℕ} (tr : SignedTree k) (s : ColumnMask h) :
    (tr.requiredCompose h).eval s = tr.eval (requiredMask s) := by
  cases h with
  | zero =>
    have he : requiredMask (k:=k) s = fun _ => false := by funext i; simp [requiredMask]
    simp [requiredCompose,eval,he]
  | succ h =>
    rw [← Fin.cons_self_tail s]
    cases hb : s 0 <;> simp [requiredCompose,eval,requiredTail_eval]

def PotentialTree.signed : {h : ℕ} → PotentialTree h → SignedTree h
  | 0, .leaf v => .leaf v
  | _+1, .branch l r => .branch l.signed r.signed

theorem PotentialTree.signed_eval {h : ℕ} (tr : PotentialTree h) (s : ColumnMask h) :
    tr.signed.eval s = (tr.eval s : ℤ) := by
  induction tr with
  | leaf v => rfl
  | branch l r ihl ihr => cases hb : s 0 <;> simp [signed,SignedTree.eval,eval,hb,ihl,ihr]

/-- Tree-local checks share each branch and avoid repeated large-table lookups. -/
theorem tree_step_sound {h k : ℕ} (P : PotentialTree h) (Q : PotentialTree k)
    (hs : ((Q.balance 0).requiredCompose h).leCheck P.signed=true)
    (hm : (Q.balance 0).antitoneCheck=true) :
    ∀ s t, ColumnLegal s t → Q.eval t ≤ P.eval s + maskCost t := by
  intro s t hl
  have ha := (Q.balance 0).antitone_sound hm (requiredMask s) t (required_le_of_legal hl)
  have hb := SignedTree.leCheck_sound _ _ hs s
  rw [SignedTree.requiredCompose_eval,PotentialTree.signed_eval] at hb
  simp only [PotentialTree.balance_eval,Nat.cast_zero,sub_zero] at ha hb
  omega

def SignedTree.allCheck : {h : ℕ} → SignedTree h → (ℤ → Bool) → Bool
  | 0, .leaf v, p => p v
  | _+1, .branch l r, p => l.allCheck p && r.allCheck p

theorem SignedTree.allCheck_sound {h : ℕ} (tr : SignedTree h) (p : ℤ → Prop)
    [DecidablePred p] (hc : tr.allCheck (fun v => decide (p v))=true) :
    ∀ s, p (tr.eval s) := by
  induction tr with
  | leaf v => exact fun _ => of_decide_eq_true hc
  | branch l r ihl ihr =>
    have hs := Bool.and_eq_true_iff.mp hc
    intro s
    cases hb : s 0 <;> simp only [eval,hb,Bool.false_eq_true,ite_false,ite_true]
    · exact ihl hs.1 _
    · exact ihr hs.2 _

theorem tree_initial_sound {h : ℕ} (P : PotentialTree h)
    (hc : (P.balance 0).allCheck (fun v => decide (v≤0))=true) :
    ∀ s, P.eval s ≤ maskCost s := by
  intro s
  have hv := SignedTree.allCheck_sound _ (fun v => v≤0) hc s
  simp only [PotentialTree.balance_eval,Nat.cast_zero,sub_zero] at hv
  omega

theorem tree_terminal_sound {h b : ℕ} (P : PotentialTree h)
    (hc : P.signed.allCheck (fun v => decide ((b : ℤ)≤v))=true) :
    ∀ s, b ≤ P.eval s := by
  intro s
  have hv := SignedTree.allCheck_sound _ (fun v => (b : ℤ)≤v) hc s
  rw [PotentialTree.signed_eval] at hv
  exact_mod_cast hv

#print axioms tree_step_sound
end Erdos168G1
