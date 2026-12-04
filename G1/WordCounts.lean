import G1.StripLocal

namespace Erdos168G1.Words

inductive Letter | L | M | R deriving DecidableEq, Repr
open Letter

def Step (a b : Letter) : Prop :=
  (a=L ∧ b=M) ∨ a=M ∨ (a=R ∧ b=L)
instance (a b : Letter) : Decidable (Step a b) := inferInstanceAs (Decidable (_ ∨ _))

def Valid : List Letter → Prop
  | [] => True
  | [_] => True
  | a::b::ws => Step a b ∧ Valid (b::ws)

def count (a : Letter) : List Letter → ℕ
  | [] => 0
  | b::ws => (if a=b then 1 else 0) + count a ws

def edges (a b : Letter) : List Letter → ℕ
  | [] => 0
  | [_] => 0
  | c::d::ws => (if a=c ∧ b=d then 1 else 0) + edges a b (d::ws)

def first (a : Letter) : List Letter → ℕ
  | [] => 0
  | b::_ => if a=b then 1 else 0

def last (a : Letter) : List Letter → ℕ
  | [] => 0
  | [b] => if a=b then 1 else 0
  | _::b::ws => last a (b::ws)

theorem lr_identity (w : List Letter) (h : Valid w) :
    count L w + last R w = count R w + edges M L w + first L w := by
  induction w with
  | nil => simp [count,last,edges,first]
  | cons a ws ih =>
    cases ws with
    | nil => cases a <;> decide
    | cons b bs =>
      have ht := ih h.2
      have hs := h.1
      cases a <;> cases b <;>
        simp only [Step, Letter.noConfusion, and_true, and_false, or_true, or_false,
          false_or, true_or, true_and, false_and] at hs <;>
        simp_all [count,last,edges,first] <;> omega

theorem lm_identity (w : List Letter) (h : Valid w) :
    count M w + last L w = count L w + edges M M w + first M w := by
  induction w with
  | nil => simp [count,last,edges,first]
  | cons a ws ih =>
    cases ws with
    | nil => cases a <;> decide
    | cons b bs =>
      have ht := ih h.2
      have hs := h.1
      cases a <;> cases b <;>
        simp only [Step, Letter.noConfusion, and_true, and_false, or_true, or_false,
          false_or, true_or, true_and, false_and] at hs <;>
        simp_all [count,last,edges,first] <;> omega

theorem lm_edges (w : List Letter) (h : Valid w) :
    edges L M w + last L w = count L w := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
    cases ws with
    | nil => cases a <;> decide
    | cons b bs =>
      have ht := ih h.2
      have hs := h.1
      cases a <;> cases b <;>
        simp only [Step, Letter.noConfusion, and_true, and_false, or_true, or_false,
          false_or, true_or, true_and, false_and] at hs <;>
        simp_all [count,last,edges,first] <;> omega

/-- The balance used in paper §§4,8–10 forbids BOTH an initial L and any M→L. -/
theorem balanced_no_ml (w : List Letter) (h : Valid w)
    (hc : count L w + last R w = count R w) :
    edges M L w = 0 ∧ first L w = 0 := by
  have := lr_identity w h
  omega

theorem total_count (w : List Letter) : count L w + count M w + count R w = w.length := by
  induction w with
  | nil => rfl
  | cons a ws ih => cases a <;> simp_all [count] <;> omega

#print axioms lr_identity
#print axioms balanced_no_ml
end Erdos168G1.Words
