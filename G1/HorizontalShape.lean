import G1.ActualStripBound
import G1.InductionRanges
import G1.RowGeometry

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
