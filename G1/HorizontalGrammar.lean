import G1.WordPositions
import Mathlib.Tactic.NormNum

namespace Erdos168G1.Words
open Letter

theorem first_le_one (a : Letter) (w : List Letter) : first a w≤1 := by
  cases w with
  | nil => exact Nat.zero_le 1
  | cons b ws => simp only [first]; split_ifs <;> omega

theorem last_le_one (a : Letter) (w : List Letter) : last a w≤1 := by
  induction w with
  | nil => simp [last]
  | cons b ws ih =>
    cases ws
    · simp only [last]; split_ifs <;> omega
    · exact ih

theorem last_total (w : List Letter) (hw : w≠[]) :
    last L w+last M w+last R w=1 := by
  induction w with
  | nil => contradiction
  | cons a ws ih =>
    cases ws with
    | nil => cases a <;> decide
    | cons b bs => simpa only [last] using ih (by simp)

theorem last_append_nonempty (a : Letter) (u v : List Letter) (hv : v≠[]) :
    last a (u++v)=last a v := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    cases he : bs++v with
    | nil => have hh := List.append_eq_nil_iff.mp he; exact False.elim (hv hh.2)
    | cons c cs => simpa only [List.cons_append,he,last] using ih

theorem power_counts (q : ℕ) :
    count L (blockPower q)=q ∧ count M (blockPower q)=q ∧ count R (blockPower q)=q := by
  induction q with
  | zero => simp [blockPower,count]
  | succ q ih => simp [blockPower,count,ih,Nat.add_comm]

theorem partial_no_extra_R {w : List Letter} (hw : PartialBlocks w)
    (hr : count R w=count L w+1) (hm : count M w=count L w) :
    w=blockPower (count L w)++[R] := by
  obtain ⟨u,v,hu,hv,rfl⟩ := partial_blocks_decompose hw
  have hcounts := blocks_counts hu
  rcases hv with rfl | rfl | rfl
  · simp only [List.append_nil] at hr
    omega
  · have hmu : count M u=count L u := by simpa [count_append,count] using hm
    have he := blocks_no_extra hu hmu
    have hl : count L (u++[R])=count L u := by simp [count_append,count]
    rw [hl]
    exact congrArg (fun x => x++[R]) he
  · simp only [count_append,count,reduceCtorEq,ite_true,ite_false,Nat.add_zero,Nat.zero_add] at hr
    omega

theorem partial_no_extra_RL {w : List Letter} (hw : PartialBlocks w)
    (hr : count R w=count L w) (hm : count L w=count M w+1) :
    w=blockPower (count M w)++[R,L] := by
  obtain ⟨u,v,hu,hv,rfl⟩ := partial_blocks_decompose hw
  have hcounts := blocks_counts hu
  rcases hv with rfl | rfl | rfl
  · simp only [List.append_nil] at hm
    omega
  · simp only [count_append,count,reduceCtorEq,ite_true,ite_false,Nat.add_zero,Nat.zero_add] at hr
    omega
  · have hmu : count M u=count L u := by simp [count_append,count] at hm; omega
    have he := blocks_no_extra hu hmu
    have hl : count M (u++[R,L])=count L u := by simp [count_append,count,hmu]
    rw [hl]
    exact congrArg (fun x => x++[R,L]) he

theorem partial_after_initial_M {w : List Letter} (hw : PartialBlocks w)
    (hf : first M w=1) : ∃ u, w=M::u ∧ PartialBlocks u := by
  cases hw with
  | nil => simp [first] at hf
  | r => simp [first] at hf
  | rl => simp [first] at hf
  | @m u hu => exact ⟨u,rfl,hu⟩
  | rlm hu => simp [first] at hf

theorem partial_initial_R {w : List Letter} (hw : PartialBlocks w)
    (hr : count R w=count L w+1) (hm : count M w=count L w+1)
    (hf : first M w=1) : w=M::(blockPower (count L w)++[R]) := by
  obtain ⟨u,rfl,hu⟩ := partial_after_initial_M hw hf
  have hr' : count R u=count L u+1 := by simpa [count] using hr
  have hm' : count M u=count L u := by simp [count] at hm; omega
  have hh := partial_no_extra_R hu hr' hm'
  simpa only [count,reduceCtorEq,ite_false,Nat.zero_add] using congrArg (List.cons M) hh

theorem partial_initial_RL {w : List Letter} (hw : PartialBlocks w)
    (hr : count R w=count L w) (hm : count M w=count L w)
    (hf : first M w=1) : w=M::(blockPower (count L w-1)++[R,L]) := by
  obtain ⟨u,rfl,hu⟩ := partial_after_initial_M hw hf
  have hr' : count R u=count L u := by simpa [count] using hr
  have hm' : count L u=count M u+1 := by simp [count] at hm; omega
  have hh := partial_no_extra_RL hu hr' hm'
  have he : count M u=count L (M::u)-1 := by simp [count]; omega
  rw [he] at hh
  exact congrArg (List.cons M) hh

theorem head212_j1_word (q u v : ℕ) (w : List Letter) (hv : Valid w)
    (huv : u+v=1) (hl : count L w+u=q+1) (hm : count M w+v=q)
    (hr : count R w=q+1) (heL : last L w≤v) (heR : last R w≤u) :
    w=blockPower q++[R] := by
  have hlr := lr_identity w hv
  have hlm := lm_identity w hv
  have hb := last_le_one L w
  have hb' := last_le_one R w
  have hu : u=1 := by omega
  have hv0 : v=0 := by omega
  have hbal : count L w+last R w=count R w := by omega
  obtain ⟨he,hf⟩ := balanced_no_ml w hv hbal
  have hh := partial_no_extra_R (partial_blocks_of_no_ML w hv he hf) (by omega) (by omega)
  have hcount : count L w=q := by omega
  simpa only [hcount] using hh

theorem head212_j0_words (q u v : ℕ) (hq : 1≤q) (w : List Letter) (hv : Valid w)
    (huv : u+v=1) (heL : last L w≤v) (heR : last R w≤u)
    (hcounts : (count L w+u=q ∧ count M w+v=q+1 ∧ count R w=q) ∨
      (count L w+u=q+1 ∧ count M w+v=q ∧ count R w=q))
    (hforce : count M w+1≤q+first M w+last M w) :
    w=blockPower q ∨ w=M::(blockPower (q-1)++[R,L]) := by
  have hlr := lr_identity w hv
  have hlm := lm_identity w hv
  have hbL := last_le_one L w
  have hbR := last_le_one R w
  have hbF := first_le_one M w
  have hne : w≠[] := by intro hh; subst w; simp [count] at hcounts; omega
  have ht := last_total w hne
  rcases hcounts with ⟨hl,hm,hr⟩ | ⟨hl,hm,hr⟩
  · have hu : u=0 := by omega
    have hv1 : v=1 := by omega
    have hbal : count L w+last R w=count R w := by omega
    obtain ⟨he,hf⟩ := balanced_no_ml w hv hbal
    have hp := partial_blocks_of_no_ML w hv he hf
    by_cases hlast : last L w=0
    · have hh := blocks_no_extra (blocks_of_no_ML w hv he hf hlast (by omega)) (by omega)
      left
      have hcount : count L w=q := by omega
      simpa only [hcount] using hh
    · have hh := partial_initial_RL hp (by omega) (by omega) (by omega)
      right
      have hcount : count L w=q := by omega
      simpa only [hcount] using hh
  · have hu : u=1 := by omega
    have hv0 : v=0 := by omega
    have heR0 : last R w=0 := by omega
    have hbal : count L w+last R w=count R w := by omega
    obtain ⟨he,hf⟩ := balanced_no_ml w hv hbal
    have hh := blocks_no_extra (blocks_of_no_ML w hv he hf (by omega) heR0) (by omega)
    left
    have hcount : count L w=q := by omega
    simpa only [hcount] using hh

theorem head212_j2_words (q u v : ℕ) (w : List Letter) (hv : Valid w)
    (huv : u+v=1) (hl : count L w+u=q+1) (hm : count M w+v=q+1)
    (hr : count R w=q+1) (heL : last L w≤v) (heR : last R w≤u)
    (hforce : count M w≤q+first M w+last M w) :
    w=blockPower q++[R,L] ∨ w=M::(blockPower q++[R]) := by
  have hlr := lr_identity w hv
  have hlm := lm_identity w hv
  have hbL := last_le_one L w
  have hbR := last_le_one R w
  have hbF := first_le_one M w
  have hne : w≠[] := by intro hh; subst w; simp [count] at hr
  have ht := last_total w hne
  obtain hu | hu : u=0 ∨ u=1 := by omega
  · have hv1 : v=1 := by omega
    have hbal : count L w+last R w=count R w := by omega
    obtain ⟨he,hf⟩ := balanced_no_ml w hv hbal
    have hh := partial_no_extra_RL (partial_blocks_of_no_ML w hv he hf) (by omega) (by omega)
    left
    have hcount : count M w=q := by omega
    simpa only [hcount] using hh
  · have hv0 : v=0 := by omega
    have hbal : count L w+last R w=count R w := by omega
    obtain ⟨he,hf⟩ := balanced_no_ml w hv hbal
    have hh := partial_initial_R (partial_blocks_of_no_ML w hv he hf) (by omega) (by omega) (by omega)
    right
    have hcount : count L w=q := by omega
    simpa only [hcount] using hh

#print axioms partial_initial_R
#print axioms partial_initial_RL
#print axioms head212_j0_words
#print axioms head212_j2_words
end Erdos168G1.Words
