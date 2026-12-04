import G1.WordCounts

namespace Erdos168G1.Words
open Letter

inductive Blocks : List Letter → Prop
  | nil : Blocks []
  | m {w} : Blocks w → Blocks (M::w)
  | rlm {w} : Blocks w → Blocks (R::L::M::w)

theorem strip_M {w : List Letter} (hv : Valid (M::w))
    (he : edges M L (M::w) = 0) (hl : last L (M::w)=0) (hr : last R (M::w)=0) :
    Valid w ∧ edges M L w=0 ∧ first L w=0 ∧ last L w=0 ∧ last R w=0 := by
  cases w with
  | nil => simp [Valid,edges,first,last]
  | cons a ws =>
    have htail := hv.2
    cases a <;> simp_all [edges,first,last] <;> omega

theorem blocks_of_no_ML (w : List Letter) (hv : Valid w)
    (he : edges M L w=0) (hf : first L w=0)
    (hl : last L w=0) (hr : last R w=0) : Blocks w := by
  cases w with
  | nil => exact .nil
  | cons a ws =>
    cases a with
    | L => simp [first] at hf
    | M =>
      obtain ⟨hv',he',hf',hl',hr'⟩ := strip_M hv he hl hr
      exact .m (blocks_of_no_ML ws hv' he' hf' hl' hr')
    | R =>
      cases ws with
      | nil => simp [last] at hr
      | cons b bs =>
        cases b with
        | M => simp [Valid,Step] at hv
        | R => simp [Valid,Step] at hv
        | L =>
          cases bs with
          | nil => simp [last] at hl
          | cons c cs =>
            cases c with
            | L => simp [Valid,Step] at hv
            | R => simp [Valid,Step] at hv
            | M =>
              have hv0 : Valid (M::cs) := hv.2.2
              have he0 : edges M L (M::cs)=0 := by simpa [edges] using he
              have hl0 : last L (M::cs)=0 := hl
              have hr0 : last R (M::cs)=0 := hr
              obtain ⟨hv',he',hf',hl',hr'⟩ := strip_M hv0 he0 hl0 hr0
              exact .rlm (blocks_of_no_ML cs hv' he' hf' hl' hr')
termination_by w.length

def blockPower : ℕ → List Letter
  | 0 => []
  | n+1 => R::L::M::blockPower n

theorem blocks_counts {w : List Letter} (h : Blocks w) :
    count L w = count R w ∧ count L w ≤ count M w := by
  induction h with
  | nil => simp [count]
  | m h ih => simp only [count] at *; simp_all; omega
  | rlm h ih => simp only [count] at *; simp_all; omega

theorem blocks_no_extra {w : List Letter} (h : Blocks w)
    (heq : count M w = count L w) : w = blockPower (count L w) := by
  induction h with
  | nil => rfl
  | @m ws h ih =>
    have := (blocks_counts h).2
    simp [count] at heq
    omega
  | @rlm ws h ih =>
    have heq' : count M ws = count L ws := by simp [count] at heq; omega
    have ht := ih heq'
    have hc : count L (R::L::M::ws) = count L ws+1 := by simp [count]; omega
    rw [hc,blockPower]
    exact congrArg (fun w => R::L::M::w) ht

theorem blocks_one_extra {w : List Letter} (h : Blocks w)
    (heq : count M w = count L w + 1) :
    ∃ i j, i+j=count L w ∧ w=blockPower i ++ M::blockPower j := by
  induction h with
  | nil => simp [count] at heq
  | @m ws h ih =>
    have ht : count M ws=count L ws := by simp [count] at heq; omega
    have hp := blocks_no_extra h ht
    refine ⟨0,count L ws,?_,?_⟩
    · simp [count]
    · change M::ws = M::blockPower (count L ws)
      exact congrArg (List.cons M) hp
  | @rlm ws h ih =>
    have ht : count M ws=count L ws+1 := by simp [count] at heq; omega
    obtain ⟨i,j,hij,hw⟩ := ih ht
    refine ⟨i+1,j,?_,?_⟩
    · simp [count]; omega
    · simp [blockPower,hw]

/-- Arbitrary-length one-switch equality language used by 122 and vertical C1. -/
theorem balanced_one_switch (w : List Letter) (hv : Valid w)
    (hrl : count R w=count L w) (hml : count M w=count L w+1)
    (hl : last L w=0) (hr : last R w=0) :
    ∃ i j, i+j=count L w ∧ w=blockPower i ++ M::blockPower j := by
  obtain ⟨he,hf⟩ := balanced_no_ml w hv (by omega)
  exact blocks_one_extra (blocks_of_no_ML w hv he hf hl hr) hml

#print axioms blocks_of_no_ML
#print axioms balanced_one_switch
end Erdos168G1.Words
