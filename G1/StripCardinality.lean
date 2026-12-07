import G1.CapReading

namespace Erdos168G1.Strip
open scoped BigOperators

theorem pop_readMask (Y : Finset Point) (b : ℕ) :
    pop (readMask Y b)=((Finset.range 3).filter (fun a => (a,b)∈Y)).card := by
  have ht : ∀ s : ColumnMask 3, pop ⟨encodeMask s,encodeMask_lt s⟩=maskCost s := by decide
  rw [show pop (readMask Y b)=maskCost (fun i : Fin 3 => decide ((i.val,b)∈Y)) from ht _]
  unfold maskCost
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,of_decide_eq_true (Finset.mem_filter.mp hi).2⟩
  · intro i hi j hj he; exact Fin.ext he
  · intro a ha
    obtain ⟨ha,hy⟩ := Finset.mem_filter.mp ha
    refine ⟨⟨a,Finset.mem_range.mp ha⟩,?_,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hy⟩

theorem full_strip_card (Y : Finset Point) (n : ℕ) :
    (Y.filter (fun p => p.1<3 ∧ p.2<n)).card = ∑ b∈Finset.range n, pop (readMask Y b) := by
  let S := Y.filter (fun p => p.1<3 ∧ p.2<n)
  have hm : (S : Set Point).MapsTo Prod.snd (Finset.range n) := by
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2.2
  have hs := Finset.card_eq_sum_card_fiberwise hm
  change S.card = _
  rw [hs]
  apply Finset.sum_congr rfl
  intro b hb
  rw [pop_readMask]
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨hp,hpb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpY,hpa,_⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpa,?_⟩
    have he : (p.1,b)=p := by
      apply Prod.ext
      · rfl
      · omega
    simpa only [he] using hpY
  · intro p hp q hq he
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    apply Prod.ext he
    omega
  · intro a ha
    obtain ⟨ha,hy⟩ := Finset.mem_filter.mp ha
    refine ⟨(a,b),Finset.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
    exact Finset.mem_filter.mpr ⟨hy,Finset.mem_range.mp ha,Finset.mem_range.mp hb⟩

theorem readRows_sum (Y : Finset Point) (b n : ℕ) :
    ((readRows Y b n).map pop).sum = ∑ i∈Finset.range n, pop (readMask Y (b+i)) := by
  induction n generalizing b with
  | zero => simp [readRows]
  | succ n ih =>
    rw [readRows,List.map_cons,List.sum_cons,ih,Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
    omega

theorem capPos_injective (n : ℕ) : Function.Injective (fun i : Fin 5 => capPos n i.val) := by
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [capPos]

def TailExhausted (Y : Finset Point) (n : ℕ) : Prop :=
  ∀ p∈Y, p.1<3 → n≤p.2 → ∃ i : Fin 5, capPos n i.val=p

theorem cap_selected_card (Y : Finset Point) (n : ℕ) (h : TailExhausted Y n) :
    capCost (readCap Y n)=(Y.filter (fun p => p.1<3 ∧ n≤p.2)).card := by
  have ht : ∀ s : ColumnMask 5, capCost ⟨encodeMask s,encodeMask_lt s⟩=maskCost s := by decide +kernel
  rw [show capCost (readCap Y n)=maskCost (fun i : Fin 5 => decide (capPos n i.val∈Y)) from ht _]
  unfold maskCost
  apply Finset.card_bij (fun i _ => capPos n i.val)
  · intro i hi
    have hy := of_decide_eq_true (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨hy,?_,?_⟩ <;> fin_cases i <;> simp [capPos]
  · intro i hi j hj he; exact capPos_injective n he
  · intro p hp
    obtain ⟨hpY,hpa,hpb⟩ := Finset.mem_filter.mp hp
    obtain ⟨i,hi⟩ := h p hpY hpa hpb
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hi⟩
    simpa only [hi,decide_eq_true_eq] using hpY

theorem strip_card (Y : Finset Point) (n : ℕ) (h : TailExhausted Y n) :
    ((readRows Y 0 n).map pop).sum+capCost (readCap Y n)=
      (Y.filter (fun p => p.1<3)).card := by
  rw [readRows_sum,cap_selected_card Y n h]
  simp only [Nat.zero_add]
  rw [← full_strip_card]
  have hs := Finset.card_filter_add_card_filter_not (s:=Y.filter (fun p => p.1<3)) (fun p => p.2<n)
  simpa only [Finset.filter_filter,not_lt] using hs

theorem last_readRows (Y : Finset Point) (b n : ℕ) :
    lastFrom (readMask Y b) (readRows Y (b+1) n)=readMask Y (b+n) := by
  induction n generalizing b with
  | zero => simp [readRows,lastFrom]
  | succ n ih =>
    simp only [readRows,lastFrom,ih]
    congr 1
    omega

#print axioms strip_card
end Erdos168G1.Strip
