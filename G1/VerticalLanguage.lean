import G1.PartialBlockGrammar

namespace Erdos168G1.Words
open Letter

theorem vertical_B_word (w : List Letter) (hv : Valid w) (hr : last R w=0)
    (hlr : count L w=count R w) (hml : count M w=count L w) :
    (∃ v, w=blockPower v) ∨
    (∃ i j, w=(blockPower i ++ M::blockPower j)++[R,L]) := by
  obtain ⟨he,hf⟩ := balanced_no_ml w hv (by omega)
  obtain ⟨u,v,hu,hv',hw⟩ := partial_blocks_decompose (partial_blocks_of_no_ML w hv he hf)
  rcases hv' with rfl | rfl | rfl
  · simp only [List.append_nil] at hw
    subst w
    exact Or.inl ⟨count L u,blocks_no_extra hu hml⟩
  · have hc := (blocks_counts hu).1
    simp [hw,count_append,count] at hlr
    omega
  · have hm : count M u=count L u+1 := by
      rw [hw] at hml
      simp [count_append,count] at hml
      omega
    obtain ⟨i,j,_,heq⟩ := blocks_one_extra hu hm
    exact Or.inr ⟨i,j,by rw [hw,heq]⟩

theorem vertical_C_word (w : List Letter) (hv : Valid w)
    (hl : last L w=0) (hr : last R w=0) (hlr : count L w=count R w)
    (hm : count M w=count L w ∨ count M w=count L w+1) :
    (∃ v, w=blockPower v) ∨ (∃ i j, w=blockPower i ++ M::blockPower j) := by
  obtain ⟨he,hf⟩ := balanced_no_ml w hv (by omega)
  have hb := blocks_of_no_ML w hv he hf hl hr
  rcases hm with hm | hm
  · exact Or.inl ⟨count L w,blocks_no_extra hb hm⟩
  · obtain ⟨i,j,_,hw⟩ := blocks_one_extra hb hm
    exact Or.inr ⟨i,j,hw⟩

def VerticalForms (w : List Letter) : Prop :=
  (∃ v, w=blockPower v) ∨
  (∃ i j, w=blockPower i ++ M::blockPower j) ∨
  (∃ i j, w=(blockPower i ++ M::blockPower j)++[R,L])

theorem blockPower_length (v : ℕ) : (blockPower v).length=3*v := by
  induction v with
  | zero => rfl
  | succ v ih => simp [blockPower,ih]; omega

theorem vertical_forms_trace (w : List Letter) (h : VerticalForms w) (hlen : 4≤w.length) :
    (w.take 3=[R,L,M] ∨ w.take 3=[M,R,L]) ∧ w[3]?≠some L := by
  rcases h with ⟨v,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩
  · cases v with
    | zero => simp [blockPower] at hlen
    | succ v =>
      cases v with
      | zero => simp [blockPower] at hlen
      | succ v => simp [blockPower]
  · cases i with
    | zero =>
      cases j with
      | zero => simp [blockPower] at hlen
      | succ j => simp [blockPower]
    | succ i =>
      cases i with
      | zero => simp [blockPower]
      | succ i => simp [blockPower]
  · cases i with
    | zero =>
      cases j with
      | zero => simp [blockPower] at hlen
      | succ j => simp [blockPower]
    | succ i =>
      cases i with
      | zero => simp [blockPower]
      | succ i => simp [blockPower]

#print axioms vertical_forms_trace
end Erdos168G1.Words
