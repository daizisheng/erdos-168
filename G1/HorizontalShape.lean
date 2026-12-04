import G1.ActualStripBound
import G1.InductionRanges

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

theorem horizontal_shape {n : ℕ} (hn : 256≤n) :
    ∃ kind, (kind=.H212 ∨ kind=.H122 ∨ kind=.H221) ∧
      HasStripShape (transpose (board n)) (rowLength n 2) kind := by
  have h01 := rowLength_mono n (b:=0) (c:=1) (by omega)
  have h12 := rowLength_mono n (b:=1) (c:=2) (by omega)
  have hh := first_three_drops hn
  rcases hh with hh | hh | hh | hh
  · refine ⟨.H122,Or.inr (Or.inl rfl),?_⟩
    intro a ha b
    rw [mem_transpose,board_rows]
    have h0 := hh.1
    have h1 := hh.2.1
    unfold drop at h0 h1
    simp only [Nat.reduceAdd] at h0 h1
    obtain rfl | rfl | rfl : a=0 ∨ a=1 ∨ a=2 := by omega
    all_goals simp only [capExtra]; omega
  · refine ⟨.H122,Or.inr (Or.inl rfl),?_⟩
    intro a ha b
    rw [mem_transpose,board_rows]
    have h0 := hh.1
    have h1 := hh.2.1
    unfold drop at h0 h1
    simp only [Nat.reduceAdd] at h0 h1
    obtain rfl | rfl | rfl : a=0 ∨ a=1 ∨ a=2 := by omega
    all_goals simp only [capExtra]; omega
  · refine ⟨.H212,Or.inl rfl,?_⟩
    intro a ha b
    rw [mem_transpose,board_rows]
    have h0 := hh.1
    have h1 := hh.2.1
    unfold drop at h0 h1
    simp only [Nat.reduceAdd] at h0 h1
    obtain rfl | rfl | rfl : a=0 ∨ a=1 ∨ a=2 := by omega
    all_goals simp only [capExtra]; omega
  · refine ⟨.H221,Or.inr (Or.inr rfl),?_⟩
    intro a ha b
    rw [mem_transpose,board_rows]
    have h0 := hh.1
    have h1 := hh.2.1
    unfold drop at h0 h1
    simp only [Nat.reduceAdd] at h0 h1
    obtain rfl | rfl | rfl : a=0 ∨ a=1 ∨ a=2 := by omega
    all_goals simp only [capExtra]; omega

theorem horizontal_strip_lower {n : ℕ} {Y : Finset Point} (hn : 256≤n)
    (hY : IsCover (board n) Y) : rowLength n 2+1≤(Y.filter (fun p => p.2<3)).card := by
  obtain ⟨kind,hkind,hshape⟩ := horizontal_shape hn
  have hp := row_positive (n:=n) (b:=2) (by norm_num; omega)
  have hh := actual_capped_strip_lower (transpose_cover hY) hp hshape
  rw [transpose_column_card] at hh
  have hc : capOffset kind=1 := by rcases hkind with rfl | rfl | rfl <;> rfl
  rwa [hc] at hh

#print axioms horizontal_strip_lower
end Erdos168G1
