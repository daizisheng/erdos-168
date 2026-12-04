import G1.HorizontalGrammar

namespace Erdos168G1.Words
open Letter

theorem blockPower_snoc (q : ℕ) : blockPower (q+1)=blockPower q++[R,L,M] := by
  induction q with
  | zero => rfl
  | succ q ih => simpa only [blockPower,List.cons_append] using congrArg (fun w => R::L::M::w) ih

theorem one_switch_suffix (i j : ℕ) (hj : 0<j) :
    ∃ u, blockPower i++M::blockPower j=u++[R,L,M] := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  refine ⟨blockPower i++M::blockPower r,?_⟩
  rw [show r.succ=r+1 from rfl,blockPower_snoc]
  simp only [List.append_assoc,List.cons_append]

theorem suffix_RLM_positions (u : List Letter) :
    (u++[R,L,M])[(u++[R,L,M]).length-3]?=some R ∧
    (u++[R,L,M])[(u++[R,L,M]).length-2]?=some L ∧
    last M (u++[R,L,M])=1 := by
  have h0 : (u++[R,L,M]).length-3=u.length := by simp
  have h1 : (u++[R,L,M]).length-2=u.length+1 := by simp
  rw [h0,h1,List.getElem?_append_right (by omega : u.length≤u.length),
    List.getElem?_append_right (by omega : u.length≤u.length+1),
    last_append_nonempty M u [R,L,M] (by simp)]
  simp [last]

theorem one_switch_first (i j : ℕ) (hi : 0<i) :
    first M (blockPower i++M::blockPower j)=0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  simp [blockPower,first]

#print axioms suffix_RLM_positions
end Erdos168G1.Words
