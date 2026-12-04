import G1.PartialBlockGrammar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Erdos168G1.Words
open Letter

def positions (a : Letter) (w : List Letter) : Finset ℕ :=
  (Finset.range w.length).filter (fun i => w[i]?=some a)

theorem positions_card (a : Letter) (w : List Letter) :
    (positions a w).card=count a w := by
  induction w with
  | nil => simp [positions,count]
  | cons b ws ih =>
    simp only [positions,Finset.card_filter,List.length_cons] at *
    rw [Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq]
    simpa only [count,eq_comm,Nat.add_comm] using
      congrArg (fun x : ℕ => x+(if b=a then 1 else 0)) ih

theorem valid_at {w : List Letter} (hv : Valid w) (i : ℕ) (hi : i+1<w.length) :
    ∃ a b, w[i]?=some a ∧ w[i+1]?=some b ∧ Step a b := by
  induction w generalizing i with
  | nil => simp at hi
  | cons a ws ih =>
    cases ws with
    | nil => simp at hi
    | cons b bs =>
      cases i with
      | zero => exact ⟨a,b,rfl,rfl,hv.1⟩
      | succ i =>
        have ht := ih hv.2 i (by simpa using hi)
        simpa only [List.getElem?_cons_succ,Nat.succ_eq_add_one] using ht

theorem last_get {w : List Letter} (h : 0<w.length) (a : Letter) :
    last a w=if w[w.length-1]?=some a then 1 else 0 := by
  induction w with
  | nil => simp at h
  | cons b ws ih =>
    cases ws with
    | nil => simp [last,eq_comm]
    | cons c cs =>
      have hh := ih (by simp)
      simpa only [List.length_cons,Nat.add_sub_cancel,List.getElem?_cons_succ,last] using hh

theorem first_get (w : List Letter) (a : Letter) :
    first a w=if w[0]?=some a then 1 else 0 := by
  cases w <;> simp [first,eq_comm]

def internalPositions (a : Letter) (w : List Letter) : Finset ℕ :=
  (positions a w).filter (fun i => 0<i ∧ i+1<w.length)

theorem internal_positions_card (a : Letter) (w : List Letter) (hw : 2≤w.length) :
    (internalPositions a w).card+first a w+last a w=count a w := by
  have hc := positions_card a w
  have h0 := Finset.card_filter_add_card_filter_not (s:=positions a w) (fun i => i=0)
  have h1 := Finset.card_filter_add_card_filter_not
    (s:=(positions a w).filter (fun i => ¬i=0)) (fun i => i=w.length-1)
  have hz : ((positions a w).filter (fun i => i=0)).card=first a w := by
    rw [first_get]
    by_cases he : w[0]?=some a
    · have hs : (positions a w).filter (fun i => i=0)={0} := by
        ext i
        simp only [positions,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · intro h; subst i; exact ⟨⟨by omega,he⟩,rfl⟩
      rw [hs,if_pos he]; rfl
    · have hs : (positions a w).filter (fun i => i=0)=∅ := by
        ext i
        simp only [positions,Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
        rintro ⟨⟨_,hm⟩,rfl⟩
        exact he hm
      rw [hs,if_neg he]; rfl
  have hl : (((positions a w).filter (fun i => ¬i=0)).filter
      (fun i => i=w.length-1)).card=last a w := by
    rw [last_get (by omega)]
    by_cases he : w[w.length-1]?=some a
    · have hs : ((positions a w).filter (fun i => ¬i=0)).filter
          (fun i => i=w.length-1)={w.length-1} := by
        ext i
        simp only [positions,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · intro h; subst i; exact ⟨⟨⟨by omega,he⟩,by omega⟩,rfl⟩
      rw [hs,if_pos he]; rfl
    · have hs : ((positions a w).filter (fun i => ¬i=0)).filter
          (fun i => i=w.length-1)=∅ := by
        ext i
        simp only [positions,Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
        rintro ⟨⟨⟨_,hm⟩,_⟩,rfl⟩
        exact he hm
      rw [hs,if_neg he]; rfl
  have hi : ((positions a w).filter (fun i => ¬i=0)).filter
      (fun i => ¬i=w.length-1)=internalPositions a w := by
    ext i
    simp only [internalPositions,positions,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hb,he⟩,h0⟩,h1⟩; exact ⟨⟨hb,he⟩,by omega,by omega⟩
    · rintro ⟨⟨hb,he⟩,h0,h1⟩; exact ⟨⟨⟨hb,he⟩,by omega⟩,by omega⟩
  rw [hz] at h0
  rw [hl,hi] at h1
  omega

#print axioms internal_positions_card
end Erdos168G1.Words
