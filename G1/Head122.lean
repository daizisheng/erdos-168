import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import G1.Head212
import G1.Staircase
import G1.ThreeRows
import G1.Words

/-! Modules merged into one file (to cut import overhead): DiagonalCounts, DiagonalMinimum, DiagonalStripCounts, Head122Geometry, Head122BottomColour, Head122FourthBudget, Head122. -/

-- ===== G1.DiagonalCounts =====
section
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
end

-- ===== G1.DiagonalMinimum =====
section
namespace Erdos168G1
open Strip

theorem failure_first_column_population {n : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y) (hfail : Y.card<g n)
    (hg2 : G1At (n/2)) (hg4 : G1At (n/4)) (hg8 : G1At (n/8)) :
    ∃ k, colSize n 0=k+1 ∧ k%3≤1 ∧ selectedColumn Y 0=k/3 := by
  obtain ⟨k,hk,h0,_,hsh,hcost,_,heq,_⟩ := vertical_failure hn hY hfail hg8
  refine ⟨k,h0,?_⟩
  rcases hsh with hsh | hsh
  · obtain ⟨_,_,hs⟩ := vertical_budget_survivors hn hY hcost hk .B (Or.inl rfl) hsh heq hg2 hg4
    rcases hs with hs | hs
    · exact ⟨by omega,hs.2.1⟩
    · cases hs.1
  · obtain ⟨_,_,hs⟩ := vertical_budget_survivors hn hY hcost hk .C (Or.inr rfl) hsh heq hg2 hg4
    rcases hs with hs | hs <;> omega

theorem head122_diagonal_minimum {n q k : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hcost : Y.card+1=g n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (hs0 : slack n 0=0) (horigin : (0,0)∉Y)
    (hl : rowLength n 2=3*q+1) (hrow : selectedRow Y 0=q+1)
    (hk : colSize n 0=k+1) (hmod : k%3≤1) (hcol : selectedColumn Y 0=k/3) :
    g n=g (n/6)+k/3+q+2 ∧ (restrictedCover n Y 1 1).card=g (n/6) := by
  obtain ⟨hl0,_,_⟩ := head122_lengths h0 h1 h2
  have he0 := diagonal_candidate_split (by omega : 1≤n) (by decide : 0<3)
    (head122_diagonal_gamma hn h0 h1 h2 0)
  have he1 := diagonal_candidate_split (by omega : 1≤n) (by decide : 1<3)
    (head122_diagonal_gamma hn h0 h1 h2 1)
  have he2 := diagonal_candidate_split (by omega : 1≤n) (by decide : 2<3)
    (head122_diagonal_gamma hn h0 h1 h2 2)
  have hr0 : rowColourCount n 0 0=q+2 := by
    rw [rowColourCount_formula n 0 0 (by decide),hl0,hl]
    norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.sub_zero]
    omega
  have hr1 : rowColourCount n 0 1=q+1 := by
    rw [rowColourCount_formula n 0 1 (by decide),hl0,hl]
    norm_num only [Nat.reduceMul,Nat.reduceMod]
    omega
  have hr2 : rowColourCount n 0 2=q+1 := by
    rw [rowColourCount_formula n 0 2 (by decide),hl0,hl]
    norm_num only [Nat.reduceMul,Nat.reduceMod]
    omega
  have hc0 : columnColourCount n 0 0=k/3+1 := by
    rw [columnColourCount_formula n 0 0 (by decide),hk]
    norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.sub_zero]
    omega
  have hc1 : columnColourCount n 0 1=k/3 := by
    rw [columnColourCount_formula n 0 1 (by decide),hk]
    norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.reduceAdd]
    omega
  have hc2 : columnColourCount n 0 2≤k/3+1 := by
    rw [columnColourCount_formula n 0 2 (by decide),hk]
    norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.reduceAdd]
    omega
  rw [hr0,hc0] at he0
  rw [hr1,hc1] at he1
  rw [hr2] at he2
  norm_num only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at he0 he1 he2
  simp only [ite_true,ite_false,sub_zero] at he0 he1 he2
  have hg0 := g_le_candidate n 0 (by decide)
  have hg1 := g_le_candidate n 1 (by decide)
  have hg2 := g_le_candidate n 2 (by decide)
  have hz : candidate n 0=g n := by unfold slack at hs0; omega
  have hmin : g (n/6)=candidate (n/6) 0 := by unfold g; omega
  have hd : g n=g (n/6)+k/3+q+2 := by omega
  have ha := selected_axes_card Y
  simp only [if_neg horigin] at ha
  rw [hrow,hcol] at ha
  have hsplit := diagonal_cover_split hY
  exact ⟨hd,by omega⟩

#print axioms failure_first_column_population
#print axioms head122_diagonal_minimum
end Erdos168G1
end

-- ===== G1.DiagonalStripCounts =====
section
namespace Erdos168G1

theorem restricted_prefix_card {n : ℕ} {Y : Finset Point} (hY : Y⊆board n)
    (x y k : ℕ) :
    ((restrictedCover n Y x y).filter (fun p => p.2<k)).card=
      (Y.filter (fun p => x≤p.1 ∧ y≤p.2 ∧ p.2<y+k)).card := by
  apply Finset.card_bij (fun p _ => shift x y p)
  · intro p hp
    obtain ⟨hp,hk⟩ := Finset.mem_filter.mp hp
    have hy := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨hy,by simp only [shift]; omega⟩
  · intro p hp q hq he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    apply Prod.ext <;> simp only [shift] at hx hy <;> omega
  · intro p hp
    obtain ⟨hp,hx,hy,hk⟩ := Finset.mem_filter.mp hp
    have hs : shift x y (p.1-x,p.2-y)=p := by
      apply Prod.ext <;> simp only [shift] <;> omega
    refine ⟨(p.1-x,p.2-y),Finset.mem_filter.mpr ⟨?_,by omega⟩,hs⟩
    exact Finset.mem_filter.mpr ⟨(shift_mem_board n x y _).mp (by rw [hs]; exact hY hp),by rwa [hs]⟩

theorem first_column_four_card {Y : Finset Point}
    (h0 : (0,0)∉Y) (h3 : (0,3)∉Y)
    (h12 : ((0,1)∈Y ∧ (0,2)∉Y) ∨ ((0,1)∉Y ∧ (0,2)∈Y)) :
    ((Y.filter (fun p => p.2<4)).filter (fun p => p.1=0)).card=1 := by
  have unique (i : ℕ) (hi : i=1 ∨ i=2) (hsel : (0,i)∈Y)
      (hother : ∀ j, (j=1 ∨ j=2) → j≠i → (0,j)∉Y) :
      (Y.filter (fun p => p.2<4)).filter (fun p => p.1=0)={(0,i)} := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hp,hb⟩,ha⟩
      have hp' : (0,p.2)∈Y := by simpa only [←ha] using hp
      have hne0 : p.2≠0 := by intro hh; rw [hh] at hp'; exact h0 hp'
      have hne3 : p.2≠3 := by intro hh; rw [hh] at hp'; exact h3 hp'
      have htwo : p.2=1 ∨ p.2=2 := by omega
      have hb' : p.2=i := by
        by_contra hh
        exact hother p.2 htwo hh hp'
      exact Prod.ext ha hb'
    · rintro rfl
      exact ⟨⟨hsel,by omega⟩,rfl⟩
  rcases h12 with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · have ho : ∀ j, (j=1 ∨ j=2) → j≠1 → (0,j)∉Y := by
      intro j hj hne
      have he : j=2 := by omega
      simpa only [he] using h2
    rw [unique 1 (Or.inl rfl) h1 ho]
    rfl
  · have ho : ∀ j, (j=1 ∨ j=2) → j≠2 → (0,j)∉Y := by
      intro j hj hne
      have he : j=1 := by omega
      simpa only [he] using h1
    rw [unique 2 (Or.inr rfl) h2 ho]
    rfl

theorem diagonal_three_row_card {n : ℕ} {Y : Finset Point} (hY : IsCover (board n) Y)
    (h0 : (0,0)∉Y) (h3 : (0,3)∉Y)
    (h12 : ((0,1)∈Y ∧ (0,2)∉Y) ∨ ((0,1)∉Y ∧ (0,2)∈Y)) :
    ((restrictedCover n Y 1 1).filter (fun p => p.2<3)).card+selectedRow Y 0+1=
      (Y.filter (fun p => p.2<4)).card := by
  have ha := Finset.card_filter_add_card_filter_not (s:=Y.filter (fun p => p.2<4)) (fun p => p.1=0)
  rw [first_column_four_card h0 h3 h12] at ha
  have hb := Finset.card_filter_add_card_filter_not
    (s:=(Y.filter (fun p => p.2<4)).filter (fun p => ¬p.1=0)) (fun p => p.2=0)
  have he0 : (((Y.filter (fun p => p.2<4)).filter (fun p => ¬p.1=0)).filter
      (fun p => p.2=0))=Y.filter (fun p => p.2=0) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hy,_⟩,_⟩,hb⟩; exact ⟨hy,hb⟩
    · rintro ⟨hy,hb⟩
      have hne : p.1≠0 := by
        intro hh
        have he : p=(0,0) := Prod.ext hh hb
        exact h0 (he ▸ hy)
      exact ⟨⟨⟨hy,by omega⟩,hne⟩,hb⟩
  have he1 : (((Y.filter (fun p => p.2<4)).filter (fun p => ¬p.1=0)).filter
      (fun p => ¬p.2=0))=Y.filter (fun p => 1≤p.1 ∧ 1≤p.2 ∧ p.2<1+3) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hy,hb⟩,ha⟩,hb'⟩; exact ⟨hy,by omega,by omega,by omega⟩
    · rintro ⟨hy,ha,hb,hb'⟩; exact ⟨⟨⟨hy,by omega⟩,by omega⟩,by omega⟩
  rw [he0,he1,←restricted_prefix_card hY.1 1 1 3] at hb
  change selectedRow Y 0+_= _ at hb
  omega

#print axioms diagonal_three_row_card
end Erdos168G1
end

-- ===== G1.Head122Geometry =====
section
namespace Erdos168G1

theorem head122_rows45 {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2) :
    rowLength n 4=rowLength n 2-3 ∧ rowLength n 5=rowLength n 2-5 := by
  obtain ⟨_,_,hl3⟩ := head122_lengths h0 h1 h2
  obtain ⟨h3,h4,_⟩ := head122_tail hn h0 h1 h2
  have h34 := rowLength_mono n (b:=3) (c:=4) (by omega)
  have h45 := rowLength_mono n (b:=4) (c:=5) (by omega)
  unfold drop at h3 h4
  simp only [Nat.reduceAdd] at h3 h4
  omega

theorem head122_diagonal_geometry {n : ℕ} (hn : 55296<n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2) :
    drop (n/6) 0=2 ∧ drop (n/6) 1=2 ∧ drop (n/6) 2=1 ∧
      rowLength (n/6) 2=rowLength n 2-3 := by
  have hp := large_row_bounds n hn
  obtain ⟨_,_,hl3⟩ := head122_lengths h0 h1 h2
  obtain ⟨h3,_,_⟩ := head122_tail (by omega) h0 h1 h2
  have hm24 := rowLength_mono n (b:=2) (c:=4) (by omega)
  have hm34 := rowLength_mono n (b:=3) (c:=4) (by omega)
  have hd0 := drop_cut n 1 1 0 (by simpa using (show 1≤rowLength n 2 from by omega))
  have hd1 := drop_cut n 1 1 1 (by simpa using (show 1≤rowLength n 3 from by omega))
  have hd2 := drop_cut n 1 1 2 (by simpa using (show 1≤rowLength n 4 from by omega))
  have hl := rowLength_cut n 1 1 2
  norm_num only [Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] at hd0 hd1 hd2 hl
  exact ⟨hd0.trans h1,hd1.trans h2,hd2.trans h3,by omega⟩

#print axioms head122_diagonal_geometry
end Erdos168G1
end

-- ===== G1.Head122BottomColour =====
section
namespace Erdos168G1

theorem head122_no_bottom_colour {n q : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hfail : Y.card<g n)
    (hg : G1At (n/27)) (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (hl : rowLength n 2=3*q+1) (c : ℕ) (hc : c=1 ∨ c=2) :
    ¬ (∀ p∈board (n/27), p.2=0 → colour p=c → p∈restrictedCover n Y 0 3) := by
  intro hh
  have he := original_whole_bottom_colour_budget (n/27)
    (by simpa using restricted_isCover hY 0 3) c hh
  obtain ⟨_,hr,_,hi⟩ := horizontal_failure hn hY hfail hg
  have hc3 : c<3 := by omega
  have hcan := horizontal_122_candidate hn h0 h1 h2 c hc3
  have hne : c≠(rowLength n 2+2)%3 := by omega
  rw [if_neg hne] at hcan
  obtain ⟨h3,h4,h5⟩ := head122_tail hn h0 h1 h2
  have hgc : gamma (n/27) c=0 := by
    have hh := gamma_row_cut n 3 c
    simpa [h3,h4,h5] using hh
  have hraw : candidate (n/27) c=(colourPoints (board (n/27)) c).card := by
    simp only [candidate,hgc,Nat.sub_zero]
  rw [hraw] at hcan
  have hle := g_le_candidate n c hc3
  omega

#print axioms head122_no_bottom_colour
end Erdos168G1
end

-- ===== G1.Head122FourthBudget =====
section
/-! Paper §6.6, Lemma `lem:fourth` (fourth-row budget): in head 122,
`X₃ + [z ∈ Y] ≤ q` with `z = (m-4,4)`. No extremal choice of the failure is used. -/

namespace Erdos168G1

/-- `z` is the last point of the bottom row of `D_{n_{1,4}}`, and it is cornerless there. -/
theorem head122_z_cornerless {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2) :
    rowLength (n/162) 0=rowLength n 2-4 ∧
      Cornerless (board (n/162)) (rowLength (n/162) 0-1,0) := by
  obtain ⟨h4,h5⟩ := head122_rows45 hn h0 h1 h2
  have hc0 := rowLength_cut n 1 4 0
  have hc1 := rowLength_cut n 1 4 1
  norm_num only [Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] at hc0 hc1
  have hp := (board_rows n 5 2).mp (mem_board.mpr (by norm_num [weight]; omega))
  refine ⟨by omega,drop_two_dead (board_rows (n/162)) (by omega)⟩

theorem head122_fourth_budget {n q : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (hl : rowLength n 2=3*q+1)
    (hstrip : (Y.filter (fun p => p.2<3)).card=rowLength n 2+1)
    (hrow : selectedRow Y 0=q+1)
    (hdiag : (restrictedCover n Y 1 1).card=g (n/6))
    (hg14 : G1At (n/162))
    (horigin : (0,0)∉Y) (h03 : (0,3)∉Y)
    (h12 : ((0,1)∈Y ∧ (0,2)∉Y) ∨ ((0,1)∉Y ∧ (0,2)∈Y)) :
    selectedRow Y 3+(if (rowLength n 2-4,4)∈Y then 1 else 0)≤q := by
  have hq := q11_above_short_recurrence n hn
  obtain ⟨_,_,_,hlen⟩ := head122_diagonal_geometry hn h0 h1 h2
  have hp := (large_row_bounds n hn).1
  obtain ⟨hz0,hdead⟩ := head122_z_cornerless (by omega) h0 h1 h2
  have hcut : IsCover (board (n/6)) (restrictedCover n Y 1 1) := by
    simpa using restricted_isCover hY 1 1
  have hc : (n/6)/27=n/162 := by rw [Nat.div_div_eq_div_mul]
  -- the restriction of `R_{1,1}(Y)` above its first three rows covers `D_{n_{1,4}}`
  have hcov' : IsCover (board (n/162))
      (restrictedCover (n/6) (restrictedCover n Y 1 1) 0 3) := by
    have hh := restricted_isCover hcut 0 3
    simpa only [Nat.pow_zero,Nat.one_mul,show 3^3=27 from rfl,hc] using hh
  have hsplit := cover_split hcut 0 3
  simp only [Nat.zero_le,true_and,not_le] at hsplit
  have hlow : g (n/162)+(if (rowLength n 2-4,4)∈Y then 1 else 0)≤
      (restrictedCover (n/6) (restrictedCover n Y 1 1) 0 3).card := by
    split_ifs with hz
    · have hsel : (rowLength (n/162) 0-1,0)∈
          restrictedCover (n/6) (restrictedCover n Y 1 1) 0 3 := by
        apply Finset.mem_filter.mpr
        refine ⟨?_,?_⟩
        · simpa only [Nat.pow_zero,Nat.one_mul,show 3^3=27 from rfl,hc] using
            (board_rows (n/162) _ 0).mpr (by omega)
        · apply Finset.mem_filter.mpr
          refine ⟨?_,?_⟩
          · apply (board_rows (n/6) _ _).mpr
            have hc3 := rowLength_cut n 1 1 3
            norm_num only [Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] at hc3
            obtain ⟨h4,_⟩ := head122_rows45 (by omega) h0 h1 h2
            simp only [shift,Nat.zero_add,Nat.add_zero]
            omega
          · have he : shift 1 1 (shift 0 3 (rowLength (n/162) 0-1,0))=(rowLength n 2-4,4) := by
              apply Prod.ext <;> simp only [shift] <;> omega
            rw [he]; exact hz
      have herase := erase_cornerless hcov' hdead
      have hl' := hg14.2 _ herase
      have hc' := Finset.card_erase_add_one hsel
      omega
    · have hl' := hg14.2 _ hcov'
      omega
  -- `g(n_{1,1}) ≤ g(n_{1,4}) + (m-3) + 2`
  have hu := (horizontal_increment hq).2
  rw [hc] at hu
  have htransfer := diagonal_three_row_card hY horigin h03 h12
  rw [hrow] at htransfer
  have hsum := selected_rows_succ Y 3
  simp only [Nat.reduceAdd] at hsum
  rw [hstrip] at hsum
  split_ifs at hlow ⊢ <;> omega

#print axioms head122_fourth_budget
end Erdos168G1
end

-- ===== G1.Head122 =====
section
namespace Erdos168G1
open Strip Words

/-- Paper Proposition `prop:122`: there is no failure with head `122`. -/
theorem head122_lower {n : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (hg2 : G1At (n/2)) (hg4 : G1At (n/4)) (hg8 : G1At (n/8))
    (hg3 : G1At (n/3)) (hg9 : G1At (n/9)) (hg27 : G1At (n/27))
    (hg162 : G1At (n/162)) : g n≤Y.card := by
  by_contra hbad
  have hfail : Y.card<g n := by omega
  obtain ⟨hcost,hrest,hstrip,hinc⟩ := horizontal_failure (by omega) hY hfail hg27
  have hlen := (large_row_bounds n hn).1
  obtain ⟨_,_,hl3⟩ := head122_lengths h0 h1 h2
  have hm1 : rowLength n 2-1+1=rowLength n 2 := by omega
  -- Y covers the strip board, which is of type H (paper §5, §6.4)
  have hS := strip_cover_at_equality (by omega) hY hstrip
  have hsb3 (a : ℕ) (ha : (a,3)∈board n) : (a,3)∈stripBoard n := (stripBoard_row (by decide)).mpr ha
  have hshape := shape_H (by omega : 256≤n) (by omega)
  have hshape' : HasStripShape (transpose (stripBoard n)) (rowLength n 2-1+1) .H := by
    rwa [hm1]
  have heq : (Y.filter (fun p => p.2<3)).card=rowLength n 2-1+2 := by omega
  obtain ⟨u,v,huv,hvalid,hwlen,hL,hM,hR,heR,heL,hdouble⟩ :=
    normalized_horizontal hS (rowLength n 2-1) .H (Or.inr rfl) hshape' heq
  simp only [hm1] at hvalid hwlen hL hM hR heR heL hdouble
  obtain ⟨hu,hv,hlastL,hlastR⟩ := hdouble trivial
  obtain ⟨_,_,hz⟩ := horizontal_population_inequalities hS (rowLength n 2-1) .H
    (Or.inr rfl) hshape' heq
  have hb := same_cover_horizontal_budget hY hcost hstrip hg3 hg9
  obtain ⟨hl,hrow0,hrow1,hrow2⟩ := head122_budget_survivor (by omega) h0 h1 h2
    (hz rfl) hb
  let q := rowLength n 2/3
  change rowLength n 2=3*q+1 at hl
  change selectedRow Y 0=q+1 at hrow0
  change selectedRow Y 1=q+1 at hrow1
  change selectedRow Y 2=q at hrow2
  have hcL : count .L (horizontalWord Y (rowLength n 2))=q := by omega
  have hcM : count .M (horizontalWord Y (rowLength n 2))=q+1 := by omega
  have hcR : count .R (horizontalWord Y (rowLength n 2))=q := by omega
  obtain ⟨i,j,hij,hword⟩ := balanced_one_switch _ hvalid (by omega) (by omega) hlastL hlastR
  rw [hcL] at hij
  obtain ⟨hs0,horigin,h12,h03⟩ := first_failure_vertical_trace hn hY hfail hg2 hg4 hg8
  obtain ⟨k,hk,hmod,hcol⟩ := failure_first_column_population hn hY hfail hg2 hg4 hg8
  have hdiag := (head122_diagonal_minimum (by omega) hY hcost h0 h1 h2 hs0 horigin
    hl hrow0 hk hmod hcol).2
  -- Lemma lem:fourth
  have hfourth := head122_fourth_budget hn hY h0 h1 h2 hl hstrip hrow0 hdiag hg162
    horigin h03 h12
  have hno1 := head122_no_bottom_colour (by omega) hY hfail hg27 h0 h1 h2 hl 1 (Or.inl rfl)
  have hno2 := head122_no_bottom_colour (by omega) hY hfail hg27 h0 h1 h2 hl 2 (Or.inr rfl)
  by_cases hi : i=0
  · subst i
    have hj : j=q := by omega
    apply hno2
    apply row3_colour_to_restriction
    exact initial_M_periodic_forced hS hsb3 (by omega) hshape (by simpa only [capOffset] using hstrip)
      hvalid (by omega) [] (by simpa only [blockPower,List.nil_append,List.append_nil,hj] using hword)
      (by omega)
  by_cases hj : j=0
  · subst j
    have hiq : i=q := by omega
    apply hno1
    apply row3_colour_to_restriction
    exact periodic_M_forced hS hsb3 (by omega) hshape (by simpa only [capOffset] using hstrip)
      hvalid (by omega) [.M] (by simpa only [blockPower,hiq] using hword) (by omega)
  obtain ⟨tail,htail⟩ := one_switch_suffix i j (by omega)
  have hw : horizontalWord Y (rowLength n 2)=tail++[.R,.L,.M] := hword.trans htail
  have htlen : (tail++[Letter.R,Letter.L,Letter.M]).length=rowLength n 2 := by rw [←hw]; exact hwlen
  have hends := suffix_RLM_positions tail
  rw [htlen] at hends
  have hfirst : first .M (horizontalWord Y (rowLength n 2))=0 := by
    rw [hword]
    exact one_switch_first i j (by omega)
  have hlast : last .M (horizontalWord Y (rowLength n 2))=1 := by rw [hw]; exact hends.2.2
  -- (eq:Mforce) gives `X₃ ≥ q`; with Lemma lem:fourth, `X₃ = q` and `z ∉ Y`
  have hf := horizontal_crossing_count hS (by omega : 2≤rowLength n 2) hshape
    (by simpa only [capOffset] using hstrip) hvalid (fun a ha => hsb3 a ((board_rows n a 3).mpr (by omega)))
  have hmissing : (rowLength n 2-4,4)∉Y := by
    intro hz; rw [if_pos hz] at hfourth; omega
  have hrow3 : selectedRow Y 3=q := by
    rw [if_neg hmissing] at hfourth; omega
  have exhaust (a : ℕ) (ha : (a,3)∈Y) : (horizontalWord Y (rowLength n 2))[a+1]?=some .M := by
    exact horizontal_crossing_exhaustion hS (by omega) hshape
      (by simpa only [capOffset] using hstrip) hvalid
      (fun a ha => hsb3 a ((board_rows n a 3).mpr (by omega))) (by omega) a ha
  have hleft : (rowLength n 2-4,3)∉Y := by
    intro hh
    have hf := exhaust _ hh
    have hx : rowLength n 2-4+1=rowLength n 2-3 := by omega
    rw [hw,hx,hends.1] at hf
    cases hf
  have hright : (rowLength n 2-3,3)∉Y := by
    intro hh
    have hf := exhaust _ hh
    have hx : rowLength n 2-3+1=rowLength n 2-2 := by omega
    rw [hw,hx,hends.2.1] at hf
    cases hf
  have h4 := (head122_rows45 (by omega) h0 h1 h2).1
  have hcorner := hY.2 (rowLength n 2-4) 3
    ((board_rows n _ _).mpr (by omega))
    ((board_rows n _ _).mpr (by omega))
    ((board_rows n _ _).mpr (by simp only [Nat.reduceAdd]; omega))
  have hx : rowLength n 2-4+1=rowLength n 2-3 := by omega
  simp only [hx,Nat.reduceAdd] at hcorner
  rcases hcorner with hh | hh | hh
  · exact hleft hh
  · exact hright hh
  · exact hmissing hh

#print axioms head122_lower
end Erdos168G1
end
