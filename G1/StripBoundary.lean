import G1.StripPopulation
import G1.HorizontalShape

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
    {kind : CapKind} (hk : kind=.H122 ∨ kind=.H221) (hs : HasStripShape D n kind)
    (he : (Y.filter (fun p => p.1<3)).card=n+1) (hout : (3,n-2)∈D) : (3,n-2)∈Y := by
  have hoff : capOffset kind=1 := by rcases hk with rfl | rfl <;> rfl
  have he' : (Y.filter (fun p => p.1<3)).card=n+capOffset kind := by omega
  have hsmall0 := strip_small_at hY (by omega : 0<n) hs he' (n-2) (by omega)
  have hsmall1 := strip_small_at hY (by omega : 0<n) hs he' (n-1) (by omega)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have hshape : HasStripShape D (m+1) kind := by simpa only [hm,Nat.succ_eq_add_one] using hs
  have hcost : (Y.filter (fun p => p.1<3)).card=m+1+capOffset kind := by omega
  obtain ⟨hf,hz,hcap⟩ := actual_capped_strip_equality hY m kind hshape hcost
  have hc := cap_legal_read hY (m+1) (by omega) kind (shape_cap hshape)
    (fun i hi => shape_full hshape i m hi (by omega))
  simp only [Nat.add_sub_cancel] at hc
  have hsmallm : Small (readMask Y m) := by simpa only [hm,Nat.succ_sub_one] using hsmall1
  have hend := (normalized_cap_double kind hk _ _ hsmallm hc (by omega)).1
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
