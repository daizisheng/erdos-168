import G1.Head212
import G1.RowGeometry
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

namespace Erdos168G1

def selectedAxes (Y : Finset Point) : ℕ :=
  (Y.filter (fun p => p.1=0 ∨ p.2=0)).card

theorem selected_axes_card (Y : Finset Point) :
    selectedAxes Y+(if (0,0)∈Y then 1 else 0)=selectedColumn Y 0+selectedRow Y 0 := by
  have hu : (Y.filter (fun p => p.1=0)) ∪ (Y.filter (fun p => p.2=0))=
      Y.filter (fun p => p.1=0 ∨ p.2=0) := by
    ext p
    simp only [Finset.mem_union,Finset.mem_filter]
    tauto
  have hi : (Y.filter (fun p => p.1=0)) ∩ (Y.filter (fun p => p.2=0))=
      if (0,0)∈Y then {(0,0)} else ∅ := by
    ext p
    simp only [Finset.mem_inter,Finset.mem_filter]
    split_ifs with h
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_,h0⟩,_,h1⟩; exact Prod.ext h0 h1
      · rintro rfl; exact ⟨⟨h,rfl⟩,h,rfl⟩
    · simp only [Finset.notMem_empty,iff_false]
      rintro ⟨⟨hp,h0⟩,_,h1⟩
      have he : p=(0,0) := Prod.ext h0 h1
      exact h (he ▸ hp)
  have hh := Finset.card_union_add_card_inter (Y.filter (fun p => p.1=0)) (Y.filter (fun p => p.2=0))
  rw [hu,hi] at hh
  change selectedAxes Y+_=selectedColumn Y 0+selectedRow Y 0 at hh
  split_ifs at hh ⊢ <;> simpa using hh

theorem diagonal_cover_split {n : ℕ} {Y : Finset Point} (hY : IsCover (board n) Y) :
    (restrictedCover n Y 1 1).card+selectedAxes Y=Y.card := by
  have hh := cover_split hY 1 1
  have he : Y.filter (fun p => ¬(1≤p.1 ∧ 1≤p.2))=Y.filter (fun p => p.1=0 ∨ p.2=0) := by
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => by omega)
  rwa [he] at hh

theorem restricted_colour_diagonal (n c : ℕ) (hc : c<3) :
    restrictedCover n (colourPoints (board n) c) 1 1=colourPoints (board (n/6)) c := by
  ext p
  have hshift := shifted_colour 1 1 p
  have hpc : colour p<3 := Nat.mod_lt _ (by decide)
  constructor
  · intro hp
    obtain ⟨hp,hq⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hcol⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨by simpa using hp,?_⟩
    omega
  · intro hp
    obtain ⟨hp,hcol⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨by simpa using hp,?_⟩
    refine Finset.mem_filter.mpr ⟨(shift_mem_board n 1 1 p).mpr (by simpa using hp),?_⟩
    omega

theorem axes_colour_counts (n c : ℕ) :
    selectedColumn (colourPoints (board n) c) 0=columnColourCount n 0 c ∧
    selectedRow (colourPoints (board n) c) 0=rowColourCount n 0 c := by
  constructor
  · unfold selectedColumn columnColourCount
    congr 1
    ext p
    simp only [colourPoints,Finset.mem_filter]
    tauto
  · unfold selectedRow rowColourCount
    congr 1
    ext p
    simp only [colourPoints,Finset.mem_filter]
    tauto

theorem diagonal_candidate_split {n c : ℕ} (hn : 1≤n) (hc : c<3)
    (hgamma : gamma (n/6) c=gamma n c) :
    (candidate n c : ℤ)=(candidate (n/6) c : ℤ)+columnColourCount n 0 c+
      rowColourCount n 0 c-(if c=0 then 1 else 0) := by
  have hs := diagonal_cover_split (colour_cover (board n) c hc)
  rw [restricted_colour_diagonal n c hc] at hs
  have ha := selected_axes_card (colourPoints (board n) c)
  obtain ⟨hc0,hr0⟩ := axes_colour_counts n c
  rw [hc0,hr0] at ha
  have hmem : (0,0)∈colourPoints (board n) c ↔ c=0 := by
    simp only [colourPoints,Finset.mem_filter,mem_board,weight,colour]
    norm_num
    omega
  simp only [hmem] at ha
  have hg0 := gamma_le_colour n c
  have hg1 := gamma_le_colour (n/6) c
  unfold candidate
  split_ifs at ha ⊢ <;> omega

theorem head122_diagonal_gamma {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2) (c : ℕ) :
    gamma (n/6) c=gamma n c := by
  obtain ⟨hl0,hl1,hl2⟩ := head122_lengths h0 h1 h2
  have hd := drop_cut n 1 1 0 (by
    have hh := (board_rows n 0 2).mp (mem_board.mpr (by norm_num [weight]; omega))
    simpa using hh)
  have hl := rowLength_cut n 1 1 0
  norm_num only [Nat.reducePow,Nat.reduceMul,Nat.zero_add] at hd hl
  simp only [gamma,hd,h1,ite_true,h0,h2,hl,hl0,hl1]
  norm_num

#print axioms diagonal_candidate_split
#print axioms head122_diagonal_gamma
end Erdos168G1
