import G1.Certificates
import G1.Columns
import G1.Staircase
import G1.Words

/-! Modules merged into one file (to cut import overhead): StripReading, CapReading, StripCardinality, ActualStripBound, StripPopulation, HorizontalShape, StripBoundary. -/

-- ===== G1.StripReading =====
section
namespace Erdos168G1.Strip

def readMask (Y : Finset Point) (b : ℕ) : Mask :=
  ⟨encodeMask (fun i : Fin 3 => decide ((i.val,b)∈Y)),encodeMask_lt _⟩

theorem readMask_bit (Y : Finset Point) (b : ℕ) (i : Fin 3) :
    bit (readMask Y b) i.val=decide ((i.val,b)∈Y) := by
  change (encodeMask (fun j : Fin 3 => decide ((j.val,b)∈Y))).testBit i.val = _
  exact encodeMask_bit (fun j : Fin 3 => decide ((j.val,b)∈Y)) i

theorem readMask_legal {D Y : Finset Point} (hY : IsCover D Y) (b : ℕ)
    (ha : (0,b)∈D) (hb : (1,b)∈D) (hc : (2,b)∈D)
    (hd : (0,b+1)∈D) (he : (1,b+1)∈D) :
    Legal (readMask Y b) (readMask Y (b+1)) := by
  have h0 := hY.2 0 b ha hb hd
  have h1 := hY.2 1 b hb hc he
  have hbits : ∀ j : Fin 3, bit (readMask Y b) j.val=decide ((j.val,b)∈Y) := readMask_bit Y b
  have hbits' : ∀ j : Fin 3, bit (readMask Y (b+1)) j.val=decide ((j.val,b+1)∈Y) := readMask_bit Y (b+1)
  unfold Legal
  rw [hbits ⟨0,by decide⟩,hbits ⟨1,by decide⟩,hbits' ⟨0,by decide⟩,
    hbits ⟨2,by decide⟩,hbits' ⟨1,by decide⟩]
  simpa only [decide_eq_true_eq] using And.intro h0 h1

def readRows (Y : Finset Point) (b : ℕ) : ℕ → List Mask
  | 0 => []
  | n+1 => readMask Y b :: readRows Y (b+1) n

theorem readRows_length (Y : Finset Point) (b n : ℕ) : (readRows Y b n).length=n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [readRows,ih]

/-- Every internal transition comes from two ACTUAL corners of the same cover. -/
theorem readRows_legal {D Y : Finset Point} (hY : IsCover D Y) (b n : ℕ)
    (hfull : ∀ i<3, ∀ j, b≤j → j≤b+n → (i,j)∈D) :
    LegalFrom (readMask Y b) (readRows Y (b+1) n) := by
  induction n generalizing b with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_,?_⟩
    · apply readMask_legal hY <;> apply hfull <;> omega
    · apply ih (b+1)
      intro i hi j hj hj'
      exact hfull i hi j (by omega) (by omega)

#print axioms readRows_legal
end Erdos168G1.Strip
end

-- ===== G1.CapReading =====
section
namespace Erdos168G1.Strip

def capPos (n : ℕ) : ℕ → Point
  | 0 => (0,n) | 1 => (1,n) | 2 => (0,n+1)
  | 3 => (1,n+1) | _ => (0,n+2)

def readCap (Y : Finset Point) (n : ℕ) : CapMask :=
  ⟨encodeMask (fun i : Fin 5 => decide (capPos n i.val∈Y)),encodeMask_lt _⟩

theorem readCap_bit (Y : Finset Point) (n : ℕ) (i : Fin 5) :
    cb (readCap Y n) i.val=decide (capPos n i.val∈Y) := by
  change (encodeMask (fun j : Fin 5 => decide (capPos n j.val∈Y))).testBit i.val = _
  exact encodeMask_bit (fun j : Fin 5 => decide (capPos n j.val∈Y)) i

def HasCap (D : Finset Point) (n : ℕ) (kind : CapKind) : Prop :=
  ∀ i : Fin 5, capPos n i.val∈D ↔ (capAllowed kind).testBit i.val=true

theorem readCap_allowed {D Y : Finset Point} (hY : Y⊆D) (n : ℕ) (kind : CapKind)
    (hcap : HasCap D n kind) : (readCap Y n).val &&& capAllowed kind = (readCap Y n).val := by
  have htest : ∀ c : CapMask, ∀ kind,
      (∀ i : Fin 5, cb c i.val=true → (capAllowed kind).testBit i.val=true) →
      c.val &&& capAllowed kind=c.val := by decide +kernel
  apply htest
  intro i hi
  rw [readCap_bit] at hi
  exact (hcap i).mp (hY (of_decide_eq_true hi))

theorem cap_legal_read {D Y : Finset Point} (hY : IsCover D Y) (n : ℕ) (hn : 0<n)
    (kind : CapKind) (hcap : HasCap D n kind)
    (hfull : ∀ i<3, (i,n-1)∈D) :
    CapLegal kind (readMask Y (n-1)) (readCap Y n) := by
  have hnr : n-1+1=n := by omega
  have hr (i : Fin 3) := readMask_bit Y (n-1) i
  have hc (i : Fin 5) := readCap_bit Y n i
  have hp (i : Fin 5) (hi : (capAllowed kind).testBit i.val=true) : capPos n i.val∈D :=
    (hcap i).mpr hi
  have hp0 : (0,n)∈D := by simpa only [capPos] using hp ⟨0,by decide⟩ (by cases kind <;> decide)
  refine ⟨readCap_allowed hY.1 n kind hcap,?_,?_,?_,?_⟩
  · have hh := hY.2 0 (n-1) (hfull 0 (by decide)) (hfull 1 (by decide)) (by simpa only [hnr] using hp0)
    rw [hr ⟨0,by decide⟩,hr ⟨1,by decide⟩,hc ⟨0,by decide⟩]
    simpa only [capPos,decide_eq_true_eq,Nat.zero_add,hnr] using hh
  · by_cases hk : kind=.B
    · exact Or.inl hk
    · have hp1 : (1,n)∈D := by simpa only [capPos] using hp ⟨1,by decide⟩ (by cases kind <;> simp_all [capAllowed] <;> decide)
      have hh := hY.2 1 (n-1) (hfull 1 (by decide)) (hfull 2 (by decide)) (by simpa only [hnr] using hp1)
      right
      rw [hr ⟨1,by decide⟩,hr ⟨2,by decide⟩,hc ⟨1,by decide⟩]
      simpa only [capPos,decide_eq_true_eq,Nat.reduceAdd,hnr] using hh
  · by_cases hk : kind=.B ∨ kind=.C
    · rcases hk with hk | hk
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
    · have hp1 : (1,n)∈D := by simpa only [capPos] using hp ⟨1,by decide⟩ (by cases kind <;> simp_all [capAllowed] <;> decide)
      have hp2 : (0,n+1)∈D := by simpa only [capPos] using hp ⟨2,by decide⟩ (by cases kind <;> simp_all [capAllowed] <;> decide)
      have hh := hY.2 0 n hp0 hp1 hp2
      right; right
      rw [hc ⟨0,by decide⟩,hc ⟨1,by decide⟩,hc ⟨2,by decide⟩]
      simpa only [capPos,decide_eq_true_eq,Nat.zero_add] using hh
  · by_cases hk : kind=.H
    · have hp2 : (0,n+1)∈D := by simpa only [capPos] using hp ⟨2,by decide⟩ (by subst hk; decide)
      have hp3 : (1,n+1)∈D := by simpa only [capPos] using hp ⟨3,by decide⟩ (by subst hk; decide)
      have hp4 : (0,n+2)∈D := by simpa only [capPos] using hp ⟨4,by decide⟩ (by subst hk; decide)
      have hh := hY.2 0 (n+1) hp2 hp3 (by simpa only [Nat.add_assoc] using hp4)
      right
      rw [hc ⟨2,by decide⟩,hc ⟨3,by decide⟩,hc ⟨4,by decide⟩]
      simpa only [capPos,decide_eq_true_eq,Nat.zero_add,Nat.add_assoc] using hh
    · left
      exact hk

#print axioms cap_legal_read
end Erdos168G1.Strip
end

-- ===== G1.StripCardinality =====
section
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
end

-- ===== G1.ActualStripBound =====
section
namespace Erdos168G1.Strip

def capExtra : CapKind → ℕ → ℕ
  | .A, 0 => 2 | .A, 1 => 1
  | .B, 0 => 1
  | .C, 0 => 1 | .C, 1 => 1
  | .H, 0 => 3 | .H, 1 => 2
  | _, _ => 0

def HasStripShape (D : Finset Point) (n : ℕ) (kind : CapKind) : Prop :=
  ∀ a<3, ∀ b, (a,b)∈D ↔ b<n+capExtra kind a

theorem shape_full {D : Finset Point} {n : ℕ} {kind : CapKind}
    (h : HasStripShape D n kind) (a b : ℕ) (ha : a<3) (hb : b<n) : (a,b)∈D :=
  (h a ha b).mpr (by omega)

theorem shape_cap {D : Finset Point} {n : ℕ} {kind : CapKind}
    (h : HasStripShape D n kind) : HasCap D n kind := by
  intro i
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  cases kind <;> fin_cases i <;> simp [capPos,h0,h1,capExtra,capAllowed] <;> decide

theorem shape_tail {D Y : Finset Point} {n : ℕ} {kind : CapKind}
    (hY : Y⊆D) (h : HasStripShape D n kind) : TailExhausted Y n := by
  intro p hp ha hb
  have hx := (h p.1 ha p.2).mp (hY hp)
  have h0 : capExtra kind 0≤3 := by cases kind <;> decide
  have h1 : capExtra kind 1≤2 := by cases kind <;> decide
  have h2 : capExtra kind 2=0 := by cases kind <;> rfl
  obtain hpa | hpa | hpa : p.1=0 ∨ p.1=1 ∨ p.1=2 := by omega
  · rw [hpa] at hx
    obtain hpb | hpb | hpb : p.2=n ∨ p.2=n+1 ∨ p.2=n+2 := by omega
    · exact ⟨0,Prod.ext (by simpa [capPos] using hpa.symm) (by simpa [capPos] using hpb.symm)⟩
    · exact ⟨2,Prod.ext (by simpa [capPos] using hpa.symm) (by simpa [capPos] using hpb.symm)⟩
    · exact ⟨4,Prod.ext (by simpa [capPos] using hpa.symm) (by simpa [capPos] using hpb.symm)⟩
  · rw [hpa] at hx
    obtain hpb | hpb : p.2=n ∨ p.2=n+1 := by omega
    · exact ⟨1,Prod.ext (by simpa [capPos] using hpa.symm) (by simpa [capPos] using hpb.symm)⟩
    · exact ⟨3,Prod.ext (by simpa [capPos] using hpa.symm) (by simpa [capPos] using hpb.symm)⟩
  · rw [hpa,h2] at hx
    omega

theorem cast_pop_sum (w : List Mask) :
    (w.map (fun b => (pop b : ℤ))).sum = (((w.map pop).sum : ℕ) : ℤ) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- The word lower bound is a bound on the SAME original cover, including its cap. -/
theorem actual_capped_strip_lower {D Y : Finset Point} (hY : IsCover D Y)
    {n : ℕ} (hn : 0<n) {kind : CapKind} (hshape : HasStripShape D n kind) :
    n+capOffset kind ≤ (Y.filter (fun p => p.1<3)).card := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have hr := readRows_legal hY 0 m (by
    intro i hi j hj hj'
    exact shape_full hshape i j hi (by omega))
  have hc := cap_legal_read hY (m+1) (by omega) kind (shape_cap hshape) (by
    intro i hi
    exact shape_full hshape i m hi (by omega))
  simp only [Nat.add_sub_cancel] at hc
  have hl := capped_strip_lower (readMask Y 0) (readRows Y 1 m) kind
    (readCap Y (m+1)) hr (by simpa only [last_readRows,Nat.zero_add] using hc)
  rw [readRows_length,cast_pop_sum] at hl
  have hs := strip_card Y (m+1) (shape_tail hY.1 hshape)
  simp only [readRows,List.map_cons,List.sum_cons,Nat.zero_add] at hs
  omega

theorem actual_capped_strip_equality {D Y : Finset Point} (hY : IsCover D Y)
    (m : ℕ) (kind : CapKind) (hshape : HasStripShape D (m+1) kind)
    (heq : (Y.filter (fun p => p.1<3)).card=m+1+capOffset kind) :
    pop (readMask Y 0)+phi (readMask Y 0)=1 ∧
    ZeroFrom (readMask Y 0) (readRows Y 1 m) ∧
    capCost (readCap Y (m+1))=capOffset kind+phi (readMask Y m) := by
  have hr := readRows_legal hY 0 m (by
    intro i hi j hj hj'
    exact shape_full hshape i j hi (by omega))
  have hc := cap_legal_read hY (m+1) (by omega) kind (shape_cap hshape) (by
    intro i hi
    exact shape_full hshape i m hi (by omega))
  simp only [Nat.add_sub_cancel] at hc
  have hs := strip_card Y (m+1) (shape_tail hY.1 hshape)
  simp only [readRows,List.map_cons,List.sum_cons,Nat.zero_add] at hs
  have hh := capped_strip_equality (readMask Y 0) (readRows Y 1 m) kind
    (readCap Y (m+1)) hr (by simpa only [last_readRows,Nat.zero_add] using hc) (by
      rw [readRows_length,cast_pop_sum]
      omega)
  simpa only [last_readRows,Nat.zero_add] using hh

#print axioms actual_capped_strip_lower
#print axioms actual_capped_strip_equality
end Erdos168G1.Strip
end

-- ===== G1.StripPopulation =====
section
namespace Erdos168G1.Strip
open scoped BigOperators

def colLetter (i : Fin 3) : Words.Letter := if i.val=0 then .L else if i.val=1 then .M else .R

theorem count_normalized (w : List Mask) (h : ∀ a∈w, Small a) (i : Fin 3) :
    (Words.count (colLetter i) (w.map asLetter) : ℤ)=columnSum (w.map normalizeMask) i := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have he : ∀ a : Mask, Small a → ∀ i : Fin 3,
        (if colLetter i=asLetter a then (1 : ℤ) else 0)=bitValue (normalizeMask a) i := by decide
    simp only [List.map_cons,Words.count,columnSum,List.map_map,List.sum_cons,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at *
    rw [he a ha i,ht]

theorem all_small (a : Mask) (bs : List Mask) (ha : Small a) (h : ZeroFrom a bs) :
    ∀ b∈a::bs, Small b := by
  induction bs generalizing a with
  | nil => simpa only [List.mem_singleton,forall_eq] using ha
  | cons b bs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact ih b (zero_step_small a b ha h.1) h.2 x hx

theorem columnSum_readRows (Y : Finset Point) (b n : ℕ) (i : Fin 3) :
    columnSum (readRows Y b n) i =
      ∑ j∈Finset.range n, (if (i.val,b+j)∈Y then (1 : ℤ) else 0) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [readRows,columnSum,List.map_cons,List.sum_cons]
    change bitValue (readMask Y b) i+columnSum (readRows Y (b+1) n) i=_
    rw [ih,Finset.sum_range_succ']
    simp only [bitValue,readMask_bit,decide_eq_true_eq,Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have he : b+1+j=b+(j+1) := by omega
    rw [he]

theorem full_column_card (Y : Finset Point) (n : ℕ) (i : Fin 3) :
    columnSum (readRows Y 0 n) i=(Y.filter (fun p => p.1=i.val ∧ p.2<n)).card := by
  rw [columnSum_readRows]
  simp only [Nat.zero_add]
  have hc : ((Finset.range n).filter (fun b => (i.val,b)∈Y)).card=
      (Y.filter (fun p => p.1=i.val ∧ p.2<n)).card := by
    apply Finset.card_bij (fun b _ => (i.val,b))
    · intro b hb
      obtain ⟨hb,hy⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hy,rfl,Finset.mem_range.mp hb⟩
    · intro b hb c hc he; exact congrArg Prod.snd he
    · intro p hp
      obtain ⟨hy,hx,ht⟩ := Finset.mem_filter.mp hp
      have he : (i.val,p.2)=p := Prod.ext hx.symm rfl
      exact ⟨p.2,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,by simpa only [he] using hy⟩,he⟩
  rw [← hc]
  simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem cap_column_card (Y : Finset Point) (n : ℕ) (h : TailExhausted Y n) (i : Fin 3) :
    capColumn (readCap Y n) i=(Y.filter (fun p => p.1=i.val ∧ n≤p.2)).card := by
  have he : ∀ s : ColumnMask 5, ∀ i : Fin 3,
      capColumn ⟨encodeMask s,encodeMask_lt s⟩ i =
      (Finset.univ.filter (fun j : Fin 5 => (capPos 0 j.val).1=i.val ∧ s j=true)).card := by decide +kernel
  rw [show capColumn (readCap Y n) i=_ from he (fun j => decide (capPos n j.val∈Y)) i]
  apply Finset.card_bij (fun j _ => capPos n j.val)
  · intro j hj
    obtain ⟨_,hx,hy⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨of_decide_eq_true hy,?_,?_⟩
    · fin_cases j <;> simpa [capPos] using hx
    · fin_cases j <;> simp [capPos]
  · intro j hj k hk heq; exact capPos_injective n heq
  · intro p hp
    obtain ⟨hy,hx,ht⟩ := Finset.mem_filter.mp hp
    obtain ⟨j,hj⟩ := h p hy (by omega) ht
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,hj⟩
    · have hh := congrArg Prod.fst hj
      fin_cases j <;> simp only [capPos] at hh ⊢ <;> omega
    · simpa only [hj,decide_eq_true_eq] using hy

theorem actual_column_sum (Y : Finset Point) (n : ℕ) (h : TailExhausted Y n) (i : Fin 3) :
    columnSum (readRows Y 0 n) i+capColumn (readCap Y n) i=(Y.filter (fun p => p.1=i.val)).card := by
  rw [full_column_card,cap_column_card Y n h]
  have hs := Finset.card_filter_add_card_filter_not (s:=Y.filter (fun p => p.1=i.val)) (fun p => p.2<n)
  simp only [Finset.filter_filter,not_lt] at hs
  omega

theorem normalized_actual_columns {D Y : Finset Point} (hY : IsCover D Y)
    (m : ℕ) (kind : CapKind) (hshape : HasStripShape D (m+1) kind)
    (heq : (Y.filter (fun p => p.1<3)).card=m+1+capOffset kind) (i : Fin 3) :
    (Words.count (colLetter i) ((readRows Y 0 (m+1)).map asLetter) : ℤ)+
      capColumn (repairCap (readMask Y m) (readCap Y (m+1))) i = (Y.filter (fun p => p.1=i.val)).card := by
  obtain ⟨hf,hz,he⟩ := actual_capped_strip_equality hY m kind hshape heq
  have hc := cap_legal_read hY (m+1) (by omega) kind (shape_cap hshape)
    (fun i hi => shape_full hshape i m hi (by omega))
  simp only [Nat.add_sub_cancel] at hc
  have hh := normalization_with_cap_columns (readMask Y 0) (readRows Y 1 m) kind
    (readCap Y (m+1)) hf hz (by simpa only [last_readRows,Nat.zero_add] using hc)
    (by simpa only [last_readRows,Nat.zero_add] using he) i
  have ha := actual_column_sum Y (m+1) (shape_tail hY.1 hshape) i
  have hs := all_small _ _ (initial_zero_small _ hf) hz
  have hcount := count_normalized (readMask Y 0::readRows Y 1 m) hs i
  simp only [last_readRows,Nat.zero_add] at hh
  simp only [readRows,Nat.zero_add] at ha ⊢
  omega

#print axioms normalized_actual_columns
end Erdos168G1.Strip
end

-- ===== G1.HorizontalShape =====
section
namespace Erdos168G1
open Strip

def transpose (D : Finset Point) : Finset Point := D.image Prod.swap

@[simp] theorem mem_transpose (D : Finset Point) (a b : ℕ) : (a,b)∈transpose D ↔ (b,a)∈D := by
  simp [transpose]

theorem transpose_cover {D Y : Finset Point} (hY : IsCover D Y) : IsCover (transpose D) (transpose Y) := by
  refine ⟨Finset.image_subset_image hY.1,?_⟩
  intro a b ha he hn
  simp only [mem_transpose] at ha he hn ⊢
  have hh := hY.2 b a ha hn he
  tauto

theorem transpose_column_card (Y : Finset Point) (x : ℕ) :
    ((transpose Y).filter (fun p => p.1<x)).card=(Y.filter (fun p => p.2<x)).card := by
  apply Finset.card_bij (fun p _ => p.swap)
  · intro p hp
    obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    exact ⟨(mem_transpose Y p.1 p.2).mp hp,hx⟩
  · intro p hp q hq he
    have hh := congrArg Prod.swap he
    simpa only [Prod.swap_swap] using hh
  · intro p hp
    obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hp
    refine ⟨p.swap,Finset.mem_filter.mpr ⟨?_,hx⟩,by simp⟩
    exact (mem_transpose Y p.2 p.1).mpr hp

/-- Paper §5: the board seen by the strip of the first three rows. When `d₀ = 2`
(heads `212`, `221`) the last point `p₀` of row `0` lies in no corner and is left out. -/
def stripBoard (n : ℕ) : Finset Point :=
  if drop n 0=2 then (board n).erase (rowLength n 0-1,0) else board n

/-- The point `p₀` that is left out (it is in no corner when `d₀ = 2`). -/
def stripDead (n : ℕ) : Point := (rowLength n 0-1,0)

theorem stripDead_cornerless {n : ℕ} (h0 : drop n 0=2) :
    Cornerless (board n) (stripDead n) := by
  apply drop_two_dead (board_rows n)
  have hm := rowLength_mono n (b:=0) (c:=1) (by omega)
  unfold drop at h0
  simp only [Nat.zero_add] at h0
  omega

theorem mem_stripBoard {n a b : ℕ} :
    (a,b)∈stripBoard n ↔ a<rowLength n b ∧ ¬(drop n 0=2 ∧ b=0 ∧ a=rowLength n 0-1) := by
  unfold stripBoard
  split_ifs with h
  · rw [Finset.mem_erase,board_rows]
    constructor
    · rintro ⟨hne,ha⟩
      exact ⟨ha,fun ⟨_,hb,ha'⟩ => hne (by rw [hb,ha'])⟩
    · rintro ⟨ha,hne⟩
      exact ⟨fun he => hne ⟨h,congrArg Prod.snd he,congrArg Prod.fst he⟩,ha⟩
  · rw [board_rows]
    exact ⟨fun ha => ⟨ha,fun hh => h hh.1⟩,fun hh => hh.1⟩

/-- Removing `p₀` from a cover of `D_n` gives a cover of the strip board. -/
theorem stripBoard_cover {n : ℕ} {Y : Finset Point} (hY : IsCover (board n) Y) :
    IsCover (stripBoard n) (if drop n 0=2 then Y.erase (stripDead n) else Y) := by
  unfold stripBoard
  split_ifs with h
  · have he := erase_cornerless hY (stripDead_cornerless h)
    refine ⟨Finset.erase_subset_erase _ hY.1,?_⟩
    intro a b ha hb hc
    exact he.2 a b (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb)
      (Finset.mem_of_mem_erase hc)
  · exact hY

/-- A cover of `D_n` that does not contain `p₀` (when `d₀ = 2`) covers the strip board. -/
theorem stripBoard_cover_of_not_mem {n : ℕ} {Y : Finset Point} (hY : IsCover (board n) Y)
    (hp : drop n 0=2 → stripDead n∉Y) : IsCover (stripBoard n) Y := by
  have hh := stripBoard_cover hY
  split_ifs at hh with h
  · rwa [Finset.erase_eq_of_notMem (hp h)] at hh
  · exact hh

theorem stripBoard_row {n a b : ℕ} (hb : 0<b) : (a,b)∈stripBoard n ↔ (a,b)∈board n := by
  rw [mem_stripBoard,board_rows]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h,fun hh => by omega⟩

theorem rows_from_drops (n : ℕ) :
    rowLength n 0=rowLength n 2+drop n 0+drop n 1 ∧ rowLength n 1=rowLength n 2+drop n 1 := by
  have h01 := rowLength_mono n (b:=0) (c:=1) (by omega)
  have h12 := rowLength_mono n (b:=1) (c:=2) (by omega)
  unfold drop
  simp only [Nat.zero_add,Nat.reduceAdd]
  omega

theorem capExtra_A : capExtra .A 0=2 ∧ capExtra .A 1=1 ∧ capExtra .A 2=0 := ⟨rfl,rfl,rfl⟩
theorem capExtra_H : capExtra .H 0=3 ∧ capExtra .H 1=2 ∧ capExtra .H 2=0 := ⟨rfl,rfl,rfl⟩

/-- Paper §5: the first three rows form a strip of type A in head `212`. -/
theorem shape_A212 {n : ℕ}
    (h0 : drop n 0=2) (h1 : drop n 1=1) :
    HasStripShape (transpose (stripBoard n)) (rowLength n 2) .A := by
  obtain ⟨e0,e1⟩ := rows_from_drops n
  obtain ⟨c0,c1,c2⟩ := capExtra_A
  intro a ha b
  rw [mem_transpose,mem_stripBoard]
  obtain rfl | rfl | rfl : a=0 ∨ a=1 ∨ a=2 := by omega
  · rw [c0]; constructor <;> intro hh <;> omega
  · rw [c1]; constructor <;> intro hh <;> omega
  · rw [c2]; constructor <;> intro hh <;> omega

/-- Paper §5: the first three rows form a strip of type H in heads `121`, `122`, `221`. -/
theorem shape_H {n : ℕ} (hn : 256≤n) (h : ¬(drop n 0=2 ∧ drop n 1=1)) :
    HasStripShape (transpose (stripBoard n)) (rowLength n 2) .H := by
  obtain ⟨e0,e1⟩ := rows_from_drops n
  obtain ⟨c0,c1,c2⟩ := capExtra_H
  have hh := first_three_drops hn
  have hd : (drop n 0=1 ∧ drop n 1=2) ∨ (drop n 0=2 ∧ drop n 1=2) := by
    rcases hh with ⟨h0,h1,_⟩ | ⟨h0,h1,_⟩ | ⟨h0,h1,_⟩ | ⟨h0,h1,_⟩
    · exact Or.inl ⟨h0,h1⟩
    · exact Or.inl ⟨h0,h1⟩
    · exact absurd ⟨h0,h1⟩ h
    · exact Or.inr ⟨h0,h1⟩
  intro a ha b
  rw [mem_transpose,mem_stripBoard]
  obtain rfl | rfl | rfl : a=0 ∨ a=1 ∨ a=2 := by omega
  · rw [c0]; constructor <;> intro hh <;> omega
  · rw [c1]; constructor <;> intro hh <;> omega
  · rw [c2]; constructor <;> intro hh <;> omega

theorem strip_shape {n : ℕ} (hn : 256≤n) :
    ∃ kind, (kind=.A ∨ kind=.H) ∧
      HasStripShape (transpose (stripBoard n)) (rowLength n 2) kind := by
  by_cases h : drop n 0=2 ∧ drop n 1=1
  · have hh := first_three_drops hn
    have h2 : drop n 2=2 := by rcases hh with hh | hh | hh | hh <;> omega
    exact ⟨.A,Or.inl rfl,shape_A212 h.1 h.2⟩
  · exact ⟨.H,Or.inr rfl,shape_H hn h⟩

/-- Paper Proposition `prop:strip` for the first three rows. -/
theorem horizontal_strip_lower {n : ℕ} {Y : Finset Point} (hn : 256≤n)
    (hY : IsCover (board n) Y) : rowLength n 2+1≤(Y.filter (fun p => p.2<3)).card := by
  obtain ⟨kind,hkind,hshape⟩ := strip_shape hn
  have hp := row_positive (n:=n) (b:=2) (by norm_num; omega)
  have hh := actual_capped_strip_lower (transpose_cover (stripBoard_cover hY)) hp hshape
  rw [transpose_column_card] at hh
  have hc : capOffset kind=1 := by rcases hkind with rfl | rfl <;> rfl
  rw [hc] at hh
  have hsub : ((if drop n 0=2 then Y.erase (stripDead n) else Y).filter
      (fun p => p.2<3)).card≤(Y.filter (fun p => p.2<3)).card := by
    apply Finset.card_le_card
    apply Finset.filter_subset_filter (fun p : Point => p.2<3)
    split_ifs
    · exact Finset.erase_subset _ _
    · exact Finset.Subset.refl _
  omega

/-- Paper §6.4: at equality the strip contains every point of `Y` in the first three rows,
so `Y` does not contain `p₀`, and `Y` covers the strip board. -/
theorem strip_cover_at_equality {n : ℕ} {Y : Finset Point} (hn : 256≤n)
    (hY : IsCover (board n) Y) (he : (Y.filter (fun p => p.2<3)).card=rowLength n 2+1) :
    IsCover (stripBoard n) Y := by
  apply stripBoard_cover_of_not_mem hY
  intro h0 hp
  have hY' := erase_cornerless hY (stripDead_cornerless h0)
  have hl := horizontal_strip_lower hn hY'
  have hf : (Y.erase (stripDead n)).filter (fun p => p.2<3)=
      (Y.filter (fun p => p.2<3)).erase (stripDead n) := Finset.filter_erase _ _ _
  have hmem : stripDead n∈Y.filter (fun p => p.2<3) :=
    Finset.mem_filter.mpr ⟨hp,by simp only [stripDead]; omega⟩
  rw [hf,Finset.card_erase_of_mem hmem] at hl
  omega

#print axioms horizontal_strip_lower
#print axioms strip_cover_at_equality
end Erdos168G1
end

-- ===== G1.StripBoundary =====
section
namespace Erdos168G1.Strip

theorem readMask_mem (Y : Finset Point) (b n i : ℕ) (hi : i<n) :
    readMask Y (b+i)∈readRows Y b n := by
  induction n generalizing b i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readRows]
    | succ i =>
      simp only [readRows,List.mem_cons]
      right
      have hh := ih (b+1) i (by omega)
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

theorem zero_readRows_at (Y : Finset Point) (b n i : ℕ)
    (h : ZeroFrom (readMask Y b) (readRows Y (b+1) n)) (hi : i<n) :
    ZeroStep (readMask Y (b+i)) (readMask Y (b+i+1)) := by
  induction n generalizing b i with
  | zero => omega
  | succ n ih =>
    change ZeroStep (readMask Y b) (readMask Y (b+1)) ∧
      ZeroFrom (readMask Y (b+1)) (readRows Y (b+1+1) n) at h
    cases i with
    | zero => simpa only [Nat.add_zero] using h.1
    | succ i =>
      have hh := ih (b+1) i h.2 (by omega)
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

theorem strip_small_at {D Y : Finset Point} (hY : IsCover D Y) {n : ℕ} (hn : 0<n)
    {kind : CapKind} (hs : HasStripShape D n kind)
    (he : (Y.filter (fun p => p.1<3)).card=n+capOffset kind) (i : ℕ) (hi : i<n) :
    Small (readMask Y i) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨hf,hz,_⟩ := actual_capped_strip_equality hY m kind hs he
  have hall := all_small _ _ (initial_zero_small _ hf) hz
  have hm := readMask_mem Y 0 (m+1) i hi
  simp only [readRows,Nat.zero_add] at hm
  exact hall _ hm

theorem outside_forced {D Y : Finset Point} (hY : IsCover D Y) (b : ℕ)
    (h0 : (2,b)∈D) (h1 : (2,b+1)∈D) (hout : (3,b)∈D)
    (s0 : Small (readMask Y b)) (s1 : Small (readMask Y (b+1)))
    (c0 : asLetter (readMask Y b)≠Words.Letter.R)
    (c1 : asLetter (readMask Y (b+1))≠Words.Letter.R) : (3,b)∈Y := by
  have ht : ∀ a : Mask, Small a → asLetter a≠Words.Letter.R → bit a 2=false := by decide
  have hb0 := ht _ s0 c0
  have hb1 := ht _ s1 c1
  rw [readMask_bit Y b ⟨2,by decide⟩] at hb0
  rw [readMask_bit Y (b+1) ⟨2,by decide⟩] at hb1
  have hn0 : (2,b)∉Y := by simpa only [decide_eq_false_iff_not] using hb0
  have hn1 : (2,b+1)∉Y := by simpa only [decide_eq_false_iff_not] using hb1
  have hh := hY.2 2 b h0 hout h1
  exact (hh.resolve_left hn0).resolve_right hn1

/-- The last ACTUAL crossing is forced by a double cap at equality.
This statement does not replace or otherwise change the original cover. -/
theorem double_cap_crossing {D Y : Finset Point} (hY : IsCover D Y) {n : ℕ} (hn : 2≤n)
    (hs : HasStripShape D n .H)
    (he : (Y.filter (fun p => p.1<3)).card=n+1) (hout : (3,n-2)∈D) : (3,n-2)∈Y := by
  have hoff : capOffset .H=1 := rfl
  have he' : (Y.filter (fun p => p.1<3)).card=n+capOffset .H := by omega
  have hsmall0 := strip_small_at hY (by omega : 0<n) hs he' (n-2) (by omega)
  have hsmall1 := strip_small_at hY (by omega : 0<n) hs he' (n-1) (by omega)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have hshape : HasStripShape D (m+1) .H := by simpa only [hm,Nat.succ_eq_add_one] using hs
  have hcost : (Y.filter (fun p => p.1<3)).card=m+1+capOffset .H := by omega
  obtain ⟨hf,hz,hcap⟩ := actual_capped_strip_equality hY m .H hshape hcost
  have hc := cap_legal_read hY (m+1) (by omega) .H (shape_cap hshape)
    (fun i hi => shape_full hshape i m hi (by omega))
  simp only [Nat.add_sub_cancel] at hc
  have hsmallm : Small (readMask Y m) := by simpa only [hm,Nat.succ_sub_one] using hsmall1
  have hend := (normalized_cap_double _ _ hsmallm hc (by omega)).1
  have hstep := zero_readRows_at Y 0 m (n-2) hz (by omega)
  simp only [Nat.zero_add] at hstep
  have hm' : n-2+1=m := by omega
  rw [hm'] at hstep
  have hsword := normalize_step _ _ hsmall0 hstep
  have hprev : asLetter (readMask Y (n-2))≠Words.Letter.R := by
    rw [hend] at hsword
    intro hh
    simp [Words.Step,hh] at hsword
  apply outside_forced hY (n-2) (shape_full hs 2 _ (by decide) (by omega))
    (shape_full hs 2 _ (by decide) (by omega)) hout hsmall0
  · simpa only [hm'] using hsmallm
  · exact hprev
  · rw [hm',hend]; decide

#print axioms double_cap_crossing
end Erdos168G1.Strip
end
