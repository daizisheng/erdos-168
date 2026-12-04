import G1.BlockGrammar

namespace Erdos168G1.Words
open Letter

inductive PartialBlocks : List Letter → Prop
  | nil : PartialBlocks []
  | r : PartialBlocks [R]
  | rl : PartialBlocks [R,L]
  | m {w} : PartialBlocks w → PartialBlocks (M::w)
  | rlm {w} : PartialBlocks w → PartialBlocks (R::L::M::w)

theorem strip_M_partial {w : List Letter} (hv : Valid (M::w))
    (he : edges M L (M::w)=0) : Valid w ∧ edges M L w=0 ∧ first L w=0 := by
  cases w with
  | nil => simp [Valid,edges,first]
  | cons a ws =>
    have htail := hv.2
    cases a <;> simp_all [edges,first] <;> omega

theorem partial_blocks_of_no_ML (w : List Letter) (hv : Valid w)
    (he : edges M L w=0) (hf : first L w=0) : PartialBlocks w := by
  cases w with
  | nil => exact .nil
  | cons a ws =>
    cases a with
    | L => simp [first] at hf
    | M =>
      obtain ⟨hv',he',hf'⟩ := strip_M_partial hv he
      exact .m (partial_blocks_of_no_ML ws hv' he' hf')
    | R =>
      cases ws with
      | nil => exact .r
      | cons b bs =>
        cases b with
        | M => simp [Valid,Step] at hv
        | R => simp [Valid,Step] at hv
        | L =>
          cases bs with
          | nil => exact .rl
          | cons c cs =>
            cases c with
            | L => simp [Valid,Step] at hv
            | R => simp [Valid,Step] at hv
            | M =>
              have hv0 : Valid (M::cs) := hv.2.2
              have he0 : edges M L (M::cs)=0 := by simpa [edges] using he
              obtain ⟨hv',he',hf'⟩ := strip_M_partial hv0 he0
              exact .rlm (partial_blocks_of_no_ML cs hv' he' hf')
termination_by w.length

theorem partial_blocks_decompose {w : List Letter} (h : PartialBlocks w) :
    ∃ u v, Blocks u ∧ (v=[] ∨ v=[R] ∨ v=[R,L]) ∧ w=u++v := by
  induction h with
  | nil => exact ⟨[],[],.nil,Or.inl rfl,rfl⟩
  | r => exact ⟨[],[R],.nil,Or.inr (Or.inl rfl),rfl⟩
  | rl => exact ⟨[],[R,L],.nil,Or.inr (Or.inr rfl),rfl⟩
  | @m w h ih =>
    obtain ⟨u,v,hu,hv,hw⟩ := ih
    exact ⟨M::u,v,.m hu,hv,by simp [hw]⟩
  | @rlm w h ih =>
    obtain ⟨u,v,hu,hv,hw⟩ := ih
    exact ⟨R::L::M::u,v,.rlm hu,hv,by simp [hw]⟩

theorem forcing_edges (w : List Letter) (hv : Valid w) :
    edges L M w+edges M M w+first M w=count M w := by
  have h1 := lm_edges w hv
  have h2 := lm_identity w hv
  omega

theorem count_append (a : Letter) (u v : List Letter) :
    count a (u++v)=count a u+count a v := by
  induction u with
  | nil => simp [count]
  | cons b bs ih => simp only [List.cons_append,count,ih]; omega

#print axioms partial_blocks_of_no_ML
#print axioms forcing_edges
end Erdos168G1.Words
