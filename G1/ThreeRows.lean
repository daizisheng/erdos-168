import G1.Columns
import G1.Staircase
import G1.Strips
import G1.Words

/-! Modules merged into one file (to cut import overhead): HorizontalFailure, ActualVertical, ColumnBudgets, VerticalWord, HorizontalWord, RowBudgets, RowDeltaForms, HorizontalBudgetApplication, HorizontalCrossings, FourthRowBudget, LosslessRecurrence, VerticalBudgetApplication, OriginalVerticalTrace, CrossingExhaustion, HorizontalPeriodicTrace. -/

-- ===== G1.HorizontalFailure =====
section
namespace Erdos168G1

theorem gamma_le_one (n c : ℕ) : gamma n c≤1 := by
  unfold gamma
  split_ifs <;> omega

theorem horizontal_candidate_bounds {n : ℕ} (hn : 6912≤n) (c : ℕ) (hc : c<3) :
    candidate (n/27) c+rowLength n 2+1≤candidate n c ∧
    candidate n c≤candidate (n/27) c+rowLength n 2+2 := by
  have hh := first_three_drops (by omega : 256≤n)
  rcases hh with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · have he := horizontal_121_221_candidate hn (Or.inl h0) h1 h2 c hc
    omega
  · have he := horizontal_122_candidate hn h0 h1 h2 c hc
    split_ifs at he <;> omega
  · have he := horizontal_212_raw hn h0 h1 h2 c hc
    have hs := gamma_le_colour (n/27) c
    have hg := gamma_le_one (n/27) c
    unfold candidate at *
    omega
  · have he := horizontal_121_221_candidate hn (Or.inr h0) h1 h2 c hc
    omega

theorem horizontal_increment {n : ℕ} (hn : 6912≤n) :
    g (n/27)+rowLength n 2+1≤g n ∧ g n≤g (n/27)+rowLength n 2+2 := by
  have h0 := horizontal_candidate_bounds hn 0 (by decide)
  have h1 := horizontal_candidate_bounds hn 1 (by decide)
  have h2 := horizontal_candidate_bounds hn 2 (by decide)
  unfold g
  omega

theorem horizontal_failure {n : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hfail : Y.card<g n)
    (hg : G1At (n/27)) :
    Y.card+1=g n ∧ (restrictedCover n Y 0 3).card=g (n/27) ∧
      (Y.filter (fun p => p.2<3)).card=rowLength n 2+1 ∧
      g n=g (n/27)+rowLength n 2+2 := by
  have hs := horizontal_strip_lower (by omega : 256≤n) hY
  have hi := (horizontal_increment hn).2
  have hh := first_failure_split (x:=0) (y:=3) (k:=rowLength n 2+1) hY hfail
    (by simpa using hg) (by simpa only [Nat.zero_le,true_and,not_le] using hs)
    (by simpa only [Nat.pow_zero,Nat.one_mul,show 3^3=27 from rfl,Nat.add_assoc] using hi)
  simpa only [Nat.pow_zero,Nat.one_mul,show 3^3=27 from rfl,Nat.zero_le,true_and,not_le,Nat.add_assoc] using hh

theorem head212_upper_raw_strict {n : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hfail : Y.card<g n)
    (hg : G1At (n/27)) (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (c : ℕ) (hc : c<3) :
    (restrictedCover n Y 0 3).card < (colourPoints (board (n/27)) c).card := by
  obtain ⟨hcost,hr,hs,hi⟩ := horizontal_failure hn hY hfail hg
  have he := horizontal_212_raw hn h0 h1 h2 c hc
  have hle : g n≤candidate n c := by
    obtain rfl | rfl | rfl : c=0 ∨ c=1 ∨ c=2 := by omega
    all_goals unfold g; omega
  omega

theorem head212_no_bottom_colour {n : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hfail : Y.card<g n)
    (hg : G1At (n/27)) (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (c : ℕ) (hc : c<3) :
    ¬ (∀ p∈board (n/27), p.2=0 → colour p=c → p∈restrictedCover n Y 0 3) := by
  intro hh
  have he := original_whole_bottom_colour_budget (n/27)
    (by simpa using restricted_isCover hY 0 3) c hh
  have hs := head212_upper_raw_strict hn hY hfail hg h0 h1 h2 c hc
  omega

#print axioms horizontal_failure
#print axioms head212_no_bottom_colour
end Erdos168G1
end

-- ===== G1.ActualVertical =====
section
namespace Erdos168G1
open Strip

theorem column_shape {n h : ℕ} {kind : CapKind}
    (hh : ∀ a<3, colSize n a=h+capExtra kind a) : HasStripShape (board n) h kind := by
  intro a ha b
  rw [col_mem_iff,hh a ha]

theorem shape_A {n k : ℕ} (hk : 0<k) (h0 : colSize n 0=k+1)
    (h1 : colSize n 1=k) (h2 : colSize n 2+1=k) : HasStripShape (board n) (k-1) .A := by
  apply column_shape
  intro a ha
  obtain rfl | rfl | rfl : a=0 ∨ a=1 ∨ a=2 := by omega
  · simp only [capExtra]; omega
  · simp only [capExtra]; omega
  · simp only [capExtra]; omega

theorem shape_B {n k : ℕ} (h0 : colSize n 0=k+1)
    (h1 : colSize n 1=k) (h2 : colSize n 2=k) : HasStripShape (board n) k .B := by
  apply column_shape
  intro a ha
  obtain rfl | rfl | rfl : a=0 ∨ a=1 ∨ a=2 := by omega
  · simpa [capExtra] using h0
  · simpa [capExtra] using h1
  · simpa [capExtra] using h2

theorem shape_C {n k : ℕ} (h0 : colSize n 0=k+1)
    (h1 : colSize n 1=k+1) (h2 : colSize n 2=k) : HasStripShape (board n) k .C := by
  apply column_shape
  intro a ha
  obtain rfl | rfl | rfl : a=0 ∨ a=1 ∨ a=2 := by omega
  · simpa [capExtra] using h0
  · simpa [capExtra] using h1
  · simpa [capExtra] using h2

theorem vertical_A_increment (n k : ℕ) (hn : 55296<n)
    (hcounts : ∀ c, c<3 → removedColumns n 3 c=k) : g n=g (n/8)+k := by
  have hx : 3≤rowLength n 3 := by
    have hp : (2,3)∈board n := by apply mem_board.mpr; norm_num [weight]; omega
    have := (board_rows n 2 3).mp hp
    omega
  have hrow : 3<rowLength n 0 := by
    have hp : (3,0)∈board n := by apply mem_board.mpr; norm_num [weight]; omega
    exact (board_rows n _ _).mp hp
  have he (c : ℕ) (hc : c<3) := candidate_columns_split n 3 c hc hx hrow (gamma_le_colour (n/2^3) c)
  have he0 := he 0 (by decide)
  have he1 := he 1 (by decide)
  have he2 := he 2 (by decide)
  rw [hcounts 0 (by decide)] at he0
  rw [hcounts 1 (by decide)] at he1
  rw [hcounts 2 (by decide)] at he2
  norm_num at he0 he1 he2
  unfold g
  omega

/-- Any failure, before choosing an extremum or normalizing it, has a literal
B/C original column strip, exact minimum cost, and a minimum Q30 restriction. -/
theorem vertical_failure {n : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y) (hfail : Y.card<g n)
    (hg : G1At (n/8)) : ∃ k,
      0<k ∧ colSize n 0=k+1 ∧ colSize n 2=k ∧
      (HasStripShape (board n) k .B ∨ HasStripShape (board n) k .C) ∧
      Y.card+1=g n ∧ (restrictedCover n Y 3 0).card=g (n/8) ∧
      (Y.filter (fun p => p.1<3)).card=k ∧ g n=g (n/8)+k+1 := by
  obtain ⟨k,h0,hA | hB | hC⟩ := vertical_shapes (by omega : 256≤n)
  · have hp := col_positive (n:=n) (a:=2) (by norm_num; omega)
    have hk : 1<k := by omega
    have hs := actual_capped_strip_lower hY (by omega : 0<k-1) (shape_A (by omega) h0 hA.1 hA.2)
    simp only [capOffset] at hs
    have hs' : k≤(Y.filter (fun p => p.1<3)).card := by omega
    have he := vertical_A_increment n k hn (fun c hc => vertical_A_counts n k c hc (by omega) h0 hA.1 hA.2)
    have hf := no_failure_of_exact_strip (x:=3) (y:=0) (k:=k) hY
      (by simpa using hg) (by simpa only [Nat.zero_le,and_true,not_le] using hs')
      (by simpa using le_of_eq he)
    omega
  · have hp := col_positive (n:=n) (a:=2) (by norm_num; omega)
    have hk : 0<k := by omega
    have hshape := shape_B h0 hB.1 hB.2
    have hs := actual_capped_strip_lower hY hk hshape
    have hi := vertical_increment n k hn (fun c hc => vertical_raw_counts n k c hc h0 hB.2 (Or.inl hB.1))
    have hf := first_failure_split (x:=3) (y:=0) (k:=k) hY hfail
      (by simpa using hg) (by simpa only [capOffset,Nat.add_zero,Nat.zero_le,and_true,not_le] using hs)
      (by simpa using hi.2)
    refine ⟨k,hk,h0,hB.2,Or.inl hshape,?_⟩
    simpa only [Nat.pow_zero,Nat.mul_one,show 2^3=8 from rfl,Nat.zero_le,and_true,not_le] using hf
  · have hp := col_positive (n:=n) (a:=2) (by norm_num; omega)
    have hk : 0<k := by omega
    have hshape := shape_C h0 hC.1 hC.2
    have hs := actual_capped_strip_lower hY hk hshape
    have hi := vertical_increment n k hn (fun c hc => vertical_raw_counts n k c hc h0 hC.2 (Or.inr hC.1))
    have hf := first_failure_split (x:=3) (y:=0) (k:=k) hY hfail
      (by simpa using hg) (by simpa only [capOffset,Nat.add_zero,Nat.zero_le,and_true,not_le] using hs)
      (by simpa using hi.2)
    refine ⟨k,hk,h0,hC.2,Or.inr hshape,?_⟩
    simpa only [Nat.pow_zero,Nat.mul_one,show 2^3=8 from rfl,Nat.zero_le,and_true,not_le] using hf

#print axioms vertical_failure
end Erdos168G1
end

-- ===== G1.ColumnBudgets =====
section
namespace Erdos168G1
open Budgets

def slack (n c : ℕ) : ℕ := candidate n c-g n
def selectedColumn (Y : Finset Point) (a : ℕ) : ℕ := (Y.filter (fun p => p.1=a)).card

theorem g_le_candidate (n c : ℕ) (hc : c<3) : g n≤candidate n c := by
  obtain rfl | rfl | rfl : c=0 ∨ c=1 ∨ c=2 := by omega
  all_goals unfold g; omega

/-- `max3 (g-y₀) (g-y₁) (g-y₂) = g - min y₀ y₁ y₂`: the shape of both candidate differences. -/
theorem max3_eq_sub_min {g x0 x1 x2 y0 y1 y2 : ℤ}
    (h0 : x0 = g-y0) (h1 : x1 = g-y1) (h2 : x2 = g-y2) : max3 x0 x1 x2 = g-min y0 (min y1 y2) := by
  subst h0 h1 h2
  unfold max3
  rw [max_sub_sub_left, max_sub_sub_left]

theorem slack_cast (n c : ℕ) (hc : c<3) : (slack n c : ℤ) = candidate n c-g n := by
  unfold slack
  rw [Nat.cast_sub (g_le_candidate n c hc)]

theorem g_cast_min (n : ℕ) :
    (g n : ℤ) = min (candidate n 0 : ℤ) (min (candidate n 1 : ℤ) (candidate n 2 : ℤ)) := by
  unfold g
  push_cast
  rfl

theorem column_candidate_difference (n x : ℕ) (hn : 55296<n) (hx : x=1 ∨ x=2 ∨ x=3) :
    (g n : ℤ)-g (n/2^x)=max3
      ((removedColumns n x 0 : ℤ)-slack n 0)
      ((removedColumns n x 1 : ℤ)-slack n 1)
      ((removedColumns n x 2 : ℤ)-slack n 2) := by
  have hrow : 3<rowLength n 0 := by
    exact (board_rows n 3 0).mp (mem_board.mpr (by norm_num [weight]; omega))
  have hrow3 : 3≤rowLength n 3 := by
    have hh := (board_rows n 2 3).mp (mem_board.mpr (by norm_num [weight]; omega))
    omega
  have he (c : ℕ) (hc : c<3) := candidate_columns_split n x c hc (by omega) (by omega)
    (gamma_le_colour (n/2^x) c)
  have h0 := he 0 (by decide)
  have h1 := he 1 (by decide)
  have h2 := he 2 (by decide)
  rw [slack_cast n 0 (by decide),slack_cast n 1 (by decide),slack_cast n 2 (by decide),
    g_cast_min (n/2^x)]
  clear he hrow hrow3 hn
  rcases hx with rfl | rfl | rfl
  · norm_num only [Nat.reduceAdd,Nat.reduceMod,Nat.reducePow] at h0 h1 h2 ⊢
    rw [max3_eq_sub_min (g := (g n : ℤ)) (y0 := (candidate (n/2) 2 : ℤ)) (y1 := (candidate (n/2) 0 : ℤ))
      (y2 := (candidate (n/2) 1 : ℤ)) (by omega) (by omega) (by omega)]
    omega
  · norm_num only [Nat.reduceAdd,Nat.reduceMod,Nat.reducePow] at h0 h1 h2 ⊢
    rw [max3_eq_sub_min (g := (g n : ℤ)) (y0 := (candidate (n/4) 1 : ℤ)) (y1 := (candidate (n/4) 2 : ℤ))
      (y2 := (candidate (n/4) 0 : ℤ)) (by omega) (by omega) (by omega)]
    omega
  · norm_num only [Nat.reduceAdd,Nat.reduceMod,Nat.reducePow] at h0 h1 h2 ⊢
    rw [max3_eq_sub_min (g := (g n : ℤ)) (y0 := (candidate (n/8) 0 : ℤ)) (y1 := (candidate (n/8) 1 : ℤ))
      (y2 := (candidate (n/8) 2 : ℤ)) (by omega) (by omega) (by omega)]

theorem same_cover_column_budgets {n k : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y) (hcost : Y.card+1=g n)
    (hs : (Y.filter (fun p => p.1<3)).card=k)
    (hg1 : G1At (n/2)) (hg2 : G1At (n/4)) :
    (selectedColumn Y 0 : ℤ)≤(g n : ℤ)-g (n/2)-1 ∧
    (k : ℤ)-((g n : ℤ)-g (n/4))+1≤selectedColumn Y 2 := by
  have h1 := lower_from_restriction (x:=1) (y:=0) hY (by simpa using hg1)
  have h2 := lower_from_restriction (x:=2) (y:=0) hY (by simpa using hg2)
  simp only [Nat.pow_zero,Nat.mul_one,Nat.zero_le,and_true,not_le] at h1 h2
  have he1 : (Y.filter (fun p => p.1<1)).card=selectedColumn Y 0 := by
    unfold selectedColumn
    congr 1
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => by omega)
  have he2 : (Y.filter (fun p => p.1<3)).card=
      (Y.filter (fun p => p.1<2)).card+selectedColumn Y 2 := by
    have hh := Finset.card_filter_add_card_filter_not (s:=Y.filter (fun p => p.1<3)) (fun p => p.1<2)
    have hh1 : (Y.filter (fun p => p.1<3)).filter (fun p => p.1<2)=Y.filter (fun p => p.1<2) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hy,_⟩,hz⟩; exact ⟨hy,hz⟩
      · rintro ⟨hy,hz⟩; exact ⟨⟨hy,by omega⟩,hz⟩
    have hh2 : (Y.filter (fun p => p.1<3)).filter (fun p => ¬ p.1<2)=Y.filter (fun p => p.1=2) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hy,hx⟩,hz⟩; exact ⟨hy,by omega⟩
      · rintro ⟨hy,hz⟩; exact ⟨⟨hy,by omega⟩,by omega⟩
    rw [hh1,hh2] at hh
    exact hh.symm
  rw [he1] at h1
  norm_num at h1 h2
  omega

#print axioms column_candidate_difference
#print axioms same_cover_column_budgets
end Erdos168G1
end

-- ===== G1.VerticalWord =====
section
namespace Erdos168G1.Strip

theorem last_asLetter (a : Mask) (bs : List Mask) (l : Words.Letter) :
    Words.last l ((a::bs).map asLetter)=(if l=asLetter (lastFrom a bs) then 1 else 0) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => exact ih b

theorem cap_column_zero (c : CapMask) (hc : capCost c=0) (i : Fin 3) : capColumn c i=0 := by
  have ht : ∀ c : CapMask, capCost c=0 → ∀ i : Fin 3, capColumn c i=0 := by decide
  exact ht c hc i

theorem normalized_vertical {D Y : Finset Point} (hY : IsCover D Y)
    (k : ℕ) (hk : 0<k) (kind : CapKind) (hkind : kind=.B ∨ kind=.C)
    (hshape : HasStripShape D k kind) (heq : (Y.filter (fun p => p.1<3)).card=k) :
    let w := (readRows Y 0 k).map asLetter
    Words.Valid w ∧ w.length=k ∧ Words.last .R w=0 ∧
      ∀ i : Fin 3, Words.count (colLetter i) w=selectedColumn Y i.val := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have hoff : capOffset kind=0 := by rcases hkind with rfl | rfl <;> rfl
  have heq' : (Y.filter (fun p => p.1<3)).card=m+1+capOffset kind := by omega
  obtain ⟨hf,hz,hc⟩ := actual_capped_strip_equality hY m kind hshape heq'
  have hs := initial_zero_small _ hf
  have ht := small_last _ _ hs hz
  simp only [last_readRows,Nat.zero_add] at ht
  have hlc := cap_legal_read hY (m+1) (by omega) kind (shape_cap hshape)
    (fun i hi => shape_full hshape i m hi (by omega))
  simp only [Nat.add_sub_cancel] at hlc
  have hend : asLetter (readMask Y m)≠Words.Letter.R := by
    rcases hkind with rfl | rfl
    · have hh := normalized_cap_B _ _ ht hlc (by simpa only [capOffset,Nat.zero_add] using hc)
      rcases hh with hh | hh <;> rw [hh] <;> decide
    · have hh := normalized_cap_C _ _ ht hlc (by simpa only [capOffset,Nat.zero_add] using hc)
      rw [hh]; decide
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [readRows,Nat.zero_add] using normalized_valid _ _ hs hz
  · rw [List.length_map,readRows_length]
  · simp only [readRows,Nat.zero_add,last_asLetter,last_readRows]
    exact if_neg (Ne.symm hend)
  · intro i
    have he := normalized_actual_columns hY m kind hshape heq' i
    have hcost := repair_cap_cost kind (readMask Y m) (readCap Y (m+1)) ht hlc hc
    rw [hoff] at hcost
    rw [cap_column_zero _ hcost i] at he
    unfold selectedColumn
    simpa only [Nat.cast_zero,Int.add_zero,Nat.cast_inj,Nat.succ_eq_add_one] using he

theorem normalized_vertical_balance {D Y : Finset Point} (hY : IsCover D Y)
    (k : ℕ) (hk : 0<k) (kind : CapKind) (hkind : kind=.B ∨ kind=.C)
    (hshape : HasStripShape D k kind) (heq : (Y.filter (fun p => p.1<3)).card=k) :
    selectedColumn Y 2≤selectedColumn Y 0 ∧
      selectedColumn Y 0+selectedColumn Y 1+selectedColumn Y 2=k := by
  obtain ⟨hv,hlen,hr,hcount⟩ := normalized_vertical hY k hk kind hkind hshape heq
  have hL := hcount ⟨0,by decide⟩
  have hM := hcount ⟨1,by decide⟩
  have hR := hcount ⟨2,by decide⟩
  simp only [colLetter] at hL hM hR
  norm_num at hL hM hR
  have hi := Words.lr_identity _ hv
  have ht := Words.total_count ((readRows Y 0 k).map asLetter)
  omega

theorem original_vertical_singletons {D Y : Finset Point} (hY : IsCover D Y)
    (k : ℕ) (hk : 0<k) (kind : CapKind) (hkind : kind=.B ∨ kind=.C)
    (hshape : HasStripShape D k kind) (heq : (Y.filter (fun p => p.1<3)).card=k)
    (hbalance : selectedColumn Y 0=selectedColumn Y 2) :
    ∀ a∈readRows Y 0 k, Singleton a := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have hoff : capOffset kind=0 := by rcases hkind with rfl | rfl <;> rfl
  have heq' : (Y.filter (fun p => p.1<3)).card=m+1+capOffset kind := by omega
  obtain ⟨hf,hz,hc⟩ := actual_capped_strip_equality hY m kind hshape heq'
  obtain ⟨hv,hlen,hr,hcount⟩ := normalized_vertical hY (m+1) (by omega) kind hkind hshape heq
  have hL := hcount ⟨0,by decide⟩
  have hR := hcount ⟨2,by decide⟩
  norm_num [colLetter] at hL hR
  have hh : Words.count .L ((readRows Y 0 (m+1)).map asLetter)+
      Words.last .R ((readRows Y 0 (m+1)).map asLetter)=
      Words.count .R ((readRows Y 0 (m+1)).map asLetter) := by omega
  simp only [readRows,Nat.zero_add] at hh ⊢
  exact original_singletons_of_balance _ _ hf hz hh

#print axioms original_vertical_singletons
end Erdos168G1.Strip
end

-- ===== G1.HorizontalWord =====
section
namespace Erdos168G1
open Strip Words

def selectedRow (Y : Finset Point) (b : ℕ) : ℕ := (Y.filter (fun p => p.2=b)).card

theorem transpose_selected_column (Y : Finset Point) (a : ℕ) :
    selectedColumn (transpose Y) a=selectedRow Y a := by
  apply Finset.card_bij (fun p _ => p.swap)
  · intro p hp
    obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(mem_transpose Y p.1 p.2).mp hp,hx⟩
  · intro p hp q hq he
    have hh := congrArg Prod.swap he
    simpa only [Prod.swap_swap] using hh
  · intro p hp
    obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hp
    exact ⟨p.swap,Finset.mem_filter.mpr ⟨(mem_transpose Y p.2 p.1).mpr hp,hx⟩,by simp⟩

def horizontalWord (Y : Finset Point) (n : ℕ) : List Letter :=
  (readRows (transpose Y) 0 n).map asLetter

theorem normalized_horizontal {D Y : Finset Point} (hY : IsCover D Y)
    (m : ℕ) (kind : CapKind) (hk : kind=.A ∨ kind=.H)
    (hshape : HasStripShape (transpose D) (m+1) kind)
    (heq : (Y.filter (fun p => p.2<3)).card=m+2) :
    ∃ u v : ℕ, u+v=1 ∧
      Valid (horizontalWord Y (m+1)) ∧ (horizontalWord Y (m+1)).length=m+1 ∧
      count .L (horizontalWord Y (m+1))+u=selectedRow Y 0 ∧
      count .M (horizontalWord Y (m+1))+v=selectedRow Y 1 ∧
      count .R (horizontalWord Y (m+1))=selectedRow Y 2 ∧
      last .R (horizontalWord Y (m+1))≤u ∧ last .L (horizontalWord Y (m+1))≤v ∧
      (kind=.H → u=1 ∧ v=0 ∧ last .L (horizontalWord Y (m+1))=0 ∧
        last .R (horizontalWord Y (m+1))=0) := by
  have ht := transpose_cover hY
  have hoff : capOffset kind=1 := by rcases hk with rfl | rfl <;> rfl
  have hcost : ((transpose Y).filter (fun p => p.1<3)).card=m+1+capOffset kind := by
    rw [transpose_column_card,heq,hoff]
  obtain ⟨hf,hz,hc⟩ := actual_capped_strip_equality ht m kind hshape hcost
  have hsmall := small_last _ _ (initial_zero_small _ hf) hz
  simp only [last_readRows,Nat.zero_add] at hsmall
  have hcap := cap_legal_read ht (m+1) (by omega) kind (shape_cap hshape)
    (fun i hi => shape_full hshape i m hi (by omega))
  simp only [Nat.add_sub_cancel] at hcap
  let cap := repairCap (readMask (transpose Y) m) (readCap (transpose Y) (m+1))
  have hrepair : capCost cap=1 := by
    exact (repair_cap_cost kind _ _ hsmall hcap hc).trans hoff
  have huv : capFirst cap+capSecond cap=1 := by
    unfold capFirst capSecond capCost at *
    omega
  have hcol (i : Fin 3) := normalized_actual_columns ht m kind hshape hcost i
  have hL := hcol ⟨0,by decide⟩
  have hM := hcol ⟨1,by decide⟩
  have hR := hcol ⟨2,by decide⟩
  change (count (colLetter 0) (horizontalWord Y (m+1)) : ℤ)+capColumn cap 0=selectedColumn (transpose Y) 0 at hL
  change (count (colLetter 1) (horizontalWord Y (m+1)) : ℤ)+capColumn cap 1=selectedColumn (transpose Y) 1 at hM
  change (count (colLetter 2) (horizontalWord Y (m+1)) : ℤ)+capColumn cap 2=selectedColumn (transpose Y) 2 at hR
  rw [transpose_selected_column] at hL hM hR
  norm_num [colLetter,capColumn] at hL hM hR
  refine ⟨capFirst cap,capSecond cap,huv,?_,?_,by omega,by omega,by omega,?_,?_,?_⟩
  · simpa only [horizontalWord,readRows,Nat.zero_add] using normalized_valid _ _ (initial_zero_small _ hf) hz
  · simp only [horizontalWord,List.length_map,readRows_length]
  · have hb : ∀ kind a c, (kind=.A ∨ kind=.H) →
        Small a → CapLegal kind a c → capCost c=1+phi a →
        (if Words.Letter.R=asLetter a then 1 else 0)≤capFirst (repairCap a c) := by decide +kernel
    have hh := hb kind _ _ hk hsmall hcap (by omega)
    simpa only [horizontalWord,readRows,Nat.zero_add,last_asLetter,last_readRows] using hh
  · have hb : ∀ kind a c, (kind=.A ∨ kind=.H) →
        Small a → CapLegal kind a c → capCost c=1+phi a →
        (if Words.Letter.L=asLetter a then 1 else 0)≤capSecond (repairCap a c) := by decide +kernel
    have hh := hb kind _ _ hk hsmall hcap (by omega)
    simpa only [horizontalWord,readRows,Nat.zero_add,last_asLetter,last_readRows] using hh
  · intro hkind
    have hb : ∀ kind a c, kind=.H → Small a → CapLegal kind a c →
        capCost c=1+phi a → capFirst (repairCap a c)=1 ∧ capSecond (repairCap a c)=0 ∧
        (if Words.Letter.L=asLetter a then 1 else 0)=0 ∧ (if Words.Letter.R=asLetter a then 1 else 0)=0 := by decide +kernel
    have hh := hb kind _ _ hkind hsmall hcap (by omega)
    simpa only [horizontalWord,readRows,Nat.zero_add,last_asLetter,last_readRows] using hh

theorem horizontal_population_inequalities {D Y : Finset Point} (hY : IsCover D Y)
    (m : ℕ) (kind : CapKind) (hk : kind=.A ∨ kind=.H)
    (hshape : HasStripShape (transpose D) (m+1) kind)
    (heq : (Y.filter (fun p => p.2<3)).card=m+2) :
    selectedRow Y 2≤selectedRow Y 0 ∧ selectedRow Y 0≤selectedRow Y 1+1 ∧
    (kind=.H → selectedRow Y 2<selectedRow Y 0) := by
  obtain ⟨u,v,huv,hvalid,hlen,hL,hM,hR,hr,hl,hdouble⟩ := normalized_horizontal hY m kind hk hshape heq
  have hlr := lr_identity _ hvalid
  have hlm := lm_identity _ hvalid
  refine ⟨by omega,by omega,?_⟩
  intro hd
  obtain ⟨hu,hv,hl',hr'⟩ := hdouble hd
  omega

#print axioms normalized_horizontal
#print axioms horizontal_population_inequalities
end Erdos168G1
end

-- ===== G1.RowBudgets =====
section
namespace Erdos168G1
open Budgets

def rowDelta (n y c : ℕ) : ℤ :=
  (removedRows n y c : ℤ)+gamma (n/3^y) ((c+y)%3)-gamma n c

theorem row_candidate_difference (n y : ℕ) (hy : y=1 ∨ y=2 ∨ y=3 ∨ y=4) :
    (g n : ℤ)-g (n/3^y)=max3 (rowDelta n y 0-slack n 0)
      (rowDelta n y 1-slack n 1) (rowDelta n y 2-slack n 2) := by
  have h0 := candidate_rows_split n y 0 (by decide)
  have h1 := candidate_rows_split n y 1 (by decide)
  have h2 := candidate_rows_split n y 2 (by decide)
  rw [slack_cast n 0 (by decide),slack_cast n 1 (by decide),slack_cast n 2 (by decide),
    g_cast_min (n/3^y)]
  unfold rowDelta
  rcases hy with rfl | rfl | rfl | rfl
  · norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod,Nat.reducePow] at h0 h1 h2 ⊢
    rw [max3_eq_sub_min (g := (g n : ℤ)) (y0 := (candidate (n/3) 1 : ℤ)) (y1 := (candidate (n/3) 2 : ℤ))
      (y2 := (candidate (n/3) 0 : ℤ)) (by omega) (by omega) (by omega)]
    omega
  · norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod,Nat.reducePow] at h0 h1 h2 ⊢
    rw [max3_eq_sub_min (g := (g n : ℤ)) (y0 := (candidate (n/9) 2 : ℤ)) (y1 := (candidate (n/9) 0 : ℤ))
      (y2 := (candidate (n/9) 1 : ℤ)) (by omega) (by omega) (by omega)]
    omega
  · norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod,Nat.reducePow] at h0 h1 h2 ⊢
    rw [max3_eq_sub_min (g := (g n : ℤ)) (y0 := (candidate (n/27) 0 : ℤ)) (y1 := (candidate (n/27) 1 : ℤ))
      (y2 := (candidate (n/27) 2 : ℤ)) (by omega) (by omega) (by omega)]
  · norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod,Nat.reducePow] at h0 h1 h2 ⊢
    rw [max3_eq_sub_min (g := (g n : ℤ)) (y0 := (candidate (n/81) 1 : ℤ)) (y1 := (candidate (n/81) 2 : ℤ))
      (y2 := (candidate (n/81) 0 : ℤ)) (by omega) (by omega) (by omega)]
    omega

theorem selected_rows_succ (Y : Finset Point) (b : ℕ) :
    (Y.filter (fun p => p.2<b+1)).card=(Y.filter (fun p => p.2<b)).card+selectedRow Y b := by
  have hs := Finset.card_filter_add_card_filter_not (s:=Y.filter (fun p => p.2<b+1)) (fun p => p.2<b)
  have h0 : (Y.filter (fun p => p.2<b+1)).filter (fun p => p.2<b)=Y.filter (fun p => p.2<b) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hy,_⟩,hb⟩; exact ⟨hy,hb⟩
    · rintro ⟨hy,hb⟩; exact ⟨⟨hy,by omega⟩,hb⟩
  have h1 : (Y.filter (fun p => p.2<b+1)).filter (fun p => ¬p.2<b)=Y.filter (fun p => p.2=b) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hy,hb⟩,hb'⟩; exact ⟨hy,by omega⟩
    · rintro ⟨hy,hb⟩; exact ⟨⟨hy,by omega⟩,by omega⟩
  rw [h0,h1] at hs
  exact hs.symm

theorem selected_rows_one (Y : Finset Point) : (Y.filter (fun p => p.2<1)).card=selectedRow Y 0 := by
  unfold selectedRow
  congr 1
  ext p
  simp only [Finset.mem_filter]
  exact and_congr_right (fun _ => by omega)

theorem same_cover_horizontal_budget {n : ℕ} {Y : Finset Point}
    (hY : IsCover (board n) Y) (hcost : Y.card+1=g n)
    (hs : (Y.filter (fun p => p.2<3)).card=rowLength n 2+1)
    (hg1 : G1At (n/3)) (hg2 : G1At (n/9)) :
    HB (rowLength n 2) (selectedRow Y 0) (selectedRow Y 1) (selectedRow Y 2)
      (max3 (rowDelta n 1 0-slack n 0) (rowDelta n 1 1-slack n 1) (rowDelta n 1 2-slack n 2))
      (max3 (rowDelta n 2 0-slack n 0) (rowDelta n 2 1-slack n 1) (rowDelta n 2 2-slack n 2)) := by
  have h1 := lower_from_restriction (x:=0) (y:=1) hY (by simpa using hg1)
  have h2 := lower_from_restriction (x:=0) (y:=2) hY (by simpa using hg2)
  simp only [Nat.pow_zero,Nat.one_mul,Nat.zero_le,true_and,not_le] at h1 h2
  rw [selected_rows_one] at h1
  have hs2 := selected_rows_succ Y 1
  rw [selected_rows_one] at hs2
  have hs3 := selected_rows_succ Y 2
  simp only [Nat.reduceAdd] at hs2 hs3
  have hd1 := row_candidate_difference n 1 (Or.inl rfl)
  have hd2 := row_candidate_difference n 2 (Or.inr (Or.inl rfl))
  norm_num only [Nat.reducePow] at h1 h2 hd1 hd2
  unfold HB
  omega

#print axioms row_candidate_difference
#print axioms same_cover_horizontal_budget
end Erdos168G1
end

-- ===== G1.RowDeltaForms =====
section
namespace Erdos168G1
open Strip Budgets

theorem head212_lengths {n : ℕ}
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2) :
    rowLength n 0=rowLength n 2+3 ∧ rowLength n 1=rowLength n 2+1 ∧
      rowLength n 2=rowLength n 3+2 := by
  have h01 := rowLength_mono n (b:=0) (c:=1) (by omega)
  have h12 := rowLength_mono n (b:=1) (c:=2) (by omega)
  have h23 := rowLength_mono n (b:=2) (c:=3) (by omega)
  unfold drop at *
  simp only [Nat.reduceAdd] at *
  omega

theorem head122_lengths {n : ℕ}
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2) :
    rowLength n 0=rowLength n 2+3 ∧ rowLength n 1=rowLength n 2+2 ∧
      rowLength n 2=rowLength n 3+2 := by
  have h01 := rowLength_mono n (b:=0) (c:=1) (by omega)
  have h12 := rowLength_mono n (b:=1) (c:=2) (by omega)
  have h23 := rowLength_mono n (b:=2) (c:=3) (by omega)
  unfold drop at *
  simp only [Nat.reduceAdd] at *
  omega

theorem head212_row_deltas {n eps : ℕ}
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (h3 : drop n 3=1+eps) (heps : eps≤1) (c : ℕ) (hc : c<3) :
    rowDelta n 1 c=(rowColourCount n 0 c : ℤ)+
      eps*(if c=rowLength n 2%3 then 1 else 0)-
      (if c=(rowLength n 2+2)%3 then 1 else 0) ∧
    rowDelta n 2 c=(rowColourCount n 0 c+rowColourCount n 1 c : ℕ)+
      (if c=rowLength n 2%3 then 1 else 0)-
      (if c=(rowLength n 2+2)%3 then 1 else 0) := by
  obtain ⟨hl0,hl1,hl2⟩ := head212_lengths h0 h1 h2
  have hg0 : gamma n c=if c=(rowLength n 2+2)%3 then 1 else 0 := by
    simp only [gamma,h0,ite_true,hl0]
    congr 2
  have hg1 := gamma_row_cut n 1 ((c+1)%3)
  have hg2 := gamma_row_cut n 2 ((c+2)%3)
  simp only [Nat.reduceAdd,h1,h2,h3,hl1] at hg1 hg2
  have he1 : gamma (n/3^1) ((c+1)%3)=
      eps*(if c=rowLength n 2%3 then 1 else 0) := by
    rw [hg1]
    obtain rfl | rfl : eps=0 ∨ eps=1 := by omega
    all_goals norm_num
    all_goals split_ifs <;> omega
  have he2 : gamma (n/3^2) ((c+2)%3)=if c=rowLength n 2%3 then 1 else 0 := by
    rw [hg2]
    norm_num only
    split_ifs <;> omega
  unfold rowDelta
  rw [removedRows_one,removedRows_two,he1,he2,hg0]
  constructor <;> simp only [Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem head122_row_deltas {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (c : ℕ) (hc : c<3) :
    rowDelta n 1 c=(rowColourCount n 0 c : ℤ) ∧
    rowDelta n 2 c=(rowColourCount n 0 c+rowColourCount n 1 c : ℕ) := by
  obtain ⟨hl0,hl1,hl2⟩ := head122_lengths h0 h1 h2
  have hg0 : gamma n c=if c=rowLength n 2%3 then 1 else 0 := by
    simp only [gamma,h0,h1,h2,hl0]
    norm_num
  have hg1 := gamma_row_cut n 1 ((c+1)%3)
  have hg2 := gamma_row_cut n 2 ((c+2)%3)
  simp only [Nat.reduceAdd,h1,h2,hl1] at hg1 hg2
  have he1 : gamma (n/3^1) ((c+1)%3)=gamma n c := by
    rw [hg1,hg0]
    norm_num only
    split_ifs <;> omega
  have he2 : gamma (n/3^2) ((c+2)%3)=gamma n c := by
    rw [hg2,hg0]
    norm_num only
    split_ifs <;> omega
  unfold rowDelta
  rw [removedRows_one,removedRows_two,he1,he2]
  constructor <;> omega

#print axioms head212_row_deltas
#print axioms head122_row_deltas
end Erdos168G1
end

-- ===== G1.HorizontalBudgetApplication =====
section
namespace Erdos168G1
open Strip Budgets

set_option maxHeartbeats 500000 in
theorem head122_budget_survivor {n : ℕ} {Y : Finset Point} (hn : 6912≤n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (hz : selectedRow Y 2<selectedRow Y 0)
    (hb : HB (rowLength n 2) (selectedRow Y 0) (selectedRow Y 1) (selectedRow Y 2)
      (max3 (rowDelta n 1 0-slack n 0) (rowDelta n 1 1-slack n 1) (rowDelta n 1 2-slack n 2))
      (max3 (rowDelta n 2 0-slack n 0) (rowDelta n 2 1-slack n 1) (rowDelta n 2 2-slack n 2))) :
    rowLength n 2=3*(rowLength n 2/3)+1 ∧
    selectedRow Y 0=rowLength n 2/3+1 ∧ selectedRow Y 1=rowLength n 2/3+1 ∧
    selectedRow Y 2=rowLength n 2/3 := by
  obtain ⟨hl0,hl1,_⟩ := head122_lengths h0 h1 h2
  obtain ⟨hd00,hd10⟩ := head122_row_deltas hn h0 h1 h2 0 (by decide)
  obtain ⟨hd01,hd11⟩ := head122_row_deltas hn h0 h1 h2 1 (by decide)
  obtain ⟨hd02,hd12⟩ := head122_row_deltas hn h0 h1 h2 2 (by decide)
  rw [hd00,hd01,hd02,hd10,hd11,hd12] at hb
  simp only [rowColourCount_formula n 0 0 (by decide),rowColourCount_formula n 0 1 (by decide),
    rowColourCount_formula n 0 2 (by decide),rowColourCount_formula n 1 0 (by decide),
    rowColourCount_formula n 1 1 (by decide),rowColourCount_formula n 1 2 (by decide),hl0,hl1] at hb
  norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.reduceAdd,Nat.sub_zero] at hb
  generalize ht : rowLength n 2=t at hb ⊢
  generalize hd0 : slack n 0=d0 at hb
  generalize hd1 : slack n 1=d1 at hb
  generalize hd2 : slack n 2=d2 at hb
  generalize hX : selectedRow Y 0=X at hb hz ⊢
  generalize hY : selectedRow Y 1=Y' at hb ⊢
  generalize hZ : selectedRow Y 2=Z at hb hz ⊢
  clear hn h0 h1 h2 hl0 hl1 hd00 hd01 hd02 hd10 hd11 hd12 ht hd0 hd1 hd2 hX hY hZ
  have hq2 : (t+2)/3=t/3+(t%3+2)/3 := by clear hb; omega
  have hq3 : (t+3)/3=t/3+1 := by clear hb; omega
  have hq4 : (t+4)/3=t/3+(t%3+4)/3 := by clear hb; omega
  have hq5 : (t+5)/3=t/3+(t%3+5)/3 := by clear hb; omega
  have ha : (t+3+2-1)/3=(t+4)/3 := by clear hb; omega
  have hb' : (t+3+2-2)/3=(t+3)/3 := by clear hb; omega
  have hc : (t+2+2-1)/3=(t+3)/3 := by clear hb; omega
  have hd : (t+2+2-2)/3=(t+2)/3 := by clear hb; omega
  have he : (t+2+2-0)/3=(t+4)/3 := by clear hb; omega
  have hf : (t+3+2)/3=(t+5)/3 := by clear hb; omega
  have hr : t%3=0 ∨ t%3=1 ∨ t%3=2 := by clear hb; omega
  rcases hr with hr | hr | hr
  all_goals
    simp only [ha,hb',hc,hd,he,hf,hq2,hq3,hq4,hq5,hr] at hb
    norm_num only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.cast_add,Nat.cast_one,
      Nat.cast_zero,zero_mul,one_mul,add_zero,sub_zero,Nat.add_zero,Nat.zero_add] at hb
    unfold HB max3 at hb
    clear hq2 hq3 hq4 hq5 ha hb' hc hd he hf
    omega

#print axioms head122_budget_survivor
end Erdos168G1
end

-- ===== G1.HorizontalCrossings =====
section
namespace Erdos168G1
open Strip Words

theorem readRows_get (Y : Finset Point) (b n i : ℕ) (hi : i<n) :
    (readRows Y b n)[i]?=some (readMask Y (b+i)) := by
  induction n generalizing b i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readRows]
    | succ i =>
      have hh := ih (b+1) i (by omega)
      simpa only [readRows,List.getElem?_cons_succ,Nat.succ_eq_add_one,
        Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

theorem horizontalWord_get (Y : Finset Point) (n i : ℕ) (hi : i<n) :
    (horizontalWord Y n)[i]?=some (asLetter (readMask (transpose Y) i)) := by
  unfold horizontalWord
  rw [List.getElem?_map,readRows_get _ 0 n i hi]
  simp only [Nat.zero_add,Option.map_some]

theorem horizontalWord_length (Y : Finset Point) (n : ℕ) :
    (horizontalWord Y n).length=n := by
  simp only [horizontalWord,List.length_map,readRows_length]

theorem horizontal_internal_M_forced {D Y : Finset Point} (hY : IsCover D Y)
    {n : ℕ} {kind : CapKind} (hn : 0<n)
    (hs : HasStripShape (transpose D) n kind)
    (he : (Y.filter (fun p => p.2<3)).card=n+capOffset kind)
    (hv : Valid (horizontalWord Y n))
    (i : ℕ) (hi0 : 0<i) (hi1 : i+1<n)
    (hm : (horizontalWord Y n)[i]?=some .M)
    (hout : (i-1,3)∈D) : (i-1,3)∈Y := by
  have ht := transpose_cover hY
  have hc : ((transpose Y).filter (fun p => p.1<3)).card=n+capOffset kind := by
    rw [transpose_column_card,he]
  have s0 := strip_small_at ht hn hs hc (i-1) (by omega)
  have s1 := strip_small_at ht hn hs hc i (by omega)
  have hlen := horizontalWord_length Y n
  obtain ⟨a,b,ha,hb,hab⟩ := valid_at hv (i-1) (by omega)
  rw [horizontalWord_get Y n (i-1) (by omega)] at ha
  have hi : i-1+1=i := by omega
  rw [hi,hm] at hb
  have hea : a=asLetter (readMask (transpose Y) (i-1)) := (Option.some.inj ha).symm
  have heb : b=.M := (Option.some.inj hb).symm
  subst a; subst b
  have hnot : asLetter (readMask (transpose Y) (i-1))≠.R := by
    intro hh
    simp [Words.Step,hh] at hab
  have hM : asLetter (readMask (transpose Y) i)=.M := by
    rw [horizontalWord_get Y n i (by omega)] at hm
    exact Option.some.inj hm
  have ho := outside_forced ht (i-1)
    (shape_full hs 2 _ (by decide) (by omega))
    (shape_full hs 2 _ (by decide) (by omega))
    ((mem_transpose D 3 (i-1)).mpr hout) s0
    (by simpa only [hi] using s1) hnot
    (by rw [hi,hM]; decide)
  exact (mem_transpose Y 3 (i-1)).mp ho

theorem horizontal_crossing_count {D Y : Finset Point} (hY : IsCover D Y)
    {n : ℕ} {kind : CapKind} (hn : 2≤n)
    (hs : HasStripShape (transpose D) n kind)
    (he : (Y.filter (fun p => p.2<3)).card=n+capOffset kind)
    (hv : Valid (horizontalWord Y n))
    (hrow : ∀ a, a+2<n → (a,3)∈D) :
    count .M (horizontalWord Y n)≤selectedRow Y 3+
      first .M (horizontalWord Y n)+last .M (horizontalWord Y n) := by
  have hlen := horizontalWord_length Y n
  have hc := internal_positions_card .M (horizontalWord Y n) (by omega)
  have hinj : (internalPositions .M (horizontalWord Y n)).card≤selectedRow Y 3 := by
    apply Finset.card_le_card_of_injOn (fun i => (i-1,3))
    · intro i hi
      obtain ⟨hp,h0,h1⟩ := Finset.mem_filter.mp hi
      obtain ⟨_,hm⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      refine ⟨?_,rfl⟩
      exact horizontal_internal_M_forced hY (by omega) hs he hv i h0 (by omega) hm
        (hrow (i-1) (by omega))
    · intro i hi j hj hij
      have hi0 := (Finset.mem_filter.mp hi).2.1
      have hj0 := (Finset.mem_filter.mp hj).2.1
      have hh := congrArg Prod.fst hij
      dsimp only at hh
      omega
  omega

#print axioms horizontal_internal_M_forced
#print axioms horizontal_crossing_count
end Erdos168G1
end

-- ===== G1.FourthRowBudget =====
section
namespace Erdos168G1
open Budgets

theorem removedRows_succ (n y c : ℕ) :
    removedRows n (y+1) c=removedRows n y c+rowColourCount n y c := by
  rw [removedRows_sum,Finset.sum_range_succ,←removedRows_sum]

theorem head212_removed_three {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (c : ℕ) (hc : c<3) : removedRows n 3 c=rowLength n 2+1+gamma n c := by
  have hr := raw_three_rows n c hc
  have he := horizontal_212_raw hn h0 h1 h2 c hc
  have hg := gamma_le_colour (n/27) c
  rw [←removedRows_three] at hr
  unfold candidate at hr he
  omega

theorem head212_fourth_delta {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (c : ℕ) (hc : c<3) :
    rowDelta n 4 c=(rowLength n 2+1 : ℕ)+rowColourCount n 3 c+
      gamma (n/81) ((c+1)%3) := by
  unfold rowDelta
  rw [show 4=3+1 from rfl,removedRows_succ,head212_removed_three hn h0 h1 h2 c hc]
  have hm : (c+(3+1))%3=(c+1)%3 := by omega
  rw [hm]
  norm_num only [Nat.reducePow]
  omega

theorem head212_fourth_row_bound {n : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hcost : Y.card+1=g n)
    (hs : (Y.filter (fun p => p.2<3)).card=rowLength n 2+1)
    (hg : G1At (n/81))
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2) :
    (selectedRow Y 3 : ℤ)≤
      max3 ((rowColourCount n 3 0 : ℤ)+gamma (n/81) 1-slack n 0)
        ((rowColourCount n 3 1 : ℤ)+gamma (n/81) 2-slack n 1)
        ((rowColourCount n 3 2 : ℤ)+gamma (n/81) 0-slack n 2)-1 := by
  have hr := lower_from_restriction (x:=0) (y:=4) hY (by simpa using hg)
  simp only [Nat.pow_zero,Nat.one_mul,Nat.zero_le,true_and,not_le,show 3^4=81 from rfl] at hr
  have hsplit := selected_rows_succ Y 3
  rw [hs] at hsplit
  have he := row_candidate_difference n 4 (Or.inr (Or.inr (Or.inr rfl)))
  rw [head212_fourth_delta hn h0 h1 h2 0 (by decide),
    head212_fourth_delta hn h0 h1 h2 1 (by decide),
    head212_fourth_delta hn h0 h1 h2 2 (by decide)] at he
  norm_num only [Nat.reduceAdd,Nat.reduceMod,Nat.reducePow,Nat.cast_add,Nat.cast_one] at he hsplit
  unfold max3 at he ⊢
  omega

theorem head212_fourth_gamma {n eps : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (h3 : drop n 3=1+eps) (heps : eps≤1) (c : ℕ) (hc : c<3) :
    gamma (n/81) ((c+1)%3)=
      if eps=0 ∧ c=(rowLength n 2+1)%3 then 1 else 0 := by
  obtain ⟨hl0,hl1,hl2⟩ := head212_lengths h0 h1 h2
  have h34 := rowLength_mono n (b:=3) (c:=4) (by omega)
  have hp : 4≤rowLength n 2 := by
    have hh := (board_rows n 3 2).mp (mem_board.mpr (by norm_num [weight]; omega))
    omega
  have hg := gamma_row_cut n 4 ((c+1)%3)
  rcases head212_tail hn h0 h1 h2 with ⟨h31,h42⟩ | ⟨h32,h41,h52,h61⟩
  · have he : eps=0 := by omega
    have hl4 : rowLength n 4+3=rowLength n 2 := by
      unfold drop at h31
      simp only [Nat.reduceAdd] at h31
      omega
    simp only [show 3^4=81 from rfl,h42,ite_true] at hg
    rw [hg,he]
    norm_num only
    simp only [true_and]
    split_ifs <;> omega
  · have he : eps=1 := by omega
    simp only [show 3^4=81 from rfl,Nat.reduceAdd,h41,h52,h61] at hg
    rw [hg,he]
    norm_num

end Erdos168G1
end

-- ===== G1.LosslessRecurrence =====
section
namespace Erdos168G1
open Strip

/-- The 121/221 recurrence, including Q11-sized boards. It pays the forced
dead point in the SAME upper restriction, without selecting a new minimum. -/
theorem head121_221_lower_recurrence {n : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hg : G1At (n/27))
    (h1 : drop n 1=2) (h2 : drop n 2=1) :
    g (n/27)+rowLength n 2+2≤Y.card := by
  have hs := horizontal_strip_lower (by omega : 256≤n) hY
  have hr := hg.2 _ (by simpa using restricted_isCover hY 0 3)
  have hsplit := cover_split hY 0 3
  simp only [Nat.zero_le,true_and,not_le] at hsplit
  have hl1 : rowLength n 1=rowLength n 2+2 := by
    have hm := rowLength_mono n (b:=1) (c:=2) (by omega)
    unfold drop at h1
    simp only [Nat.reduceAdd] at h1
    omega
  have hl3 : rowLength n 3=rowLength n 2-1 := by
    have hm := rowLength_mono n (b:=2) (c:=3) (by omega)
    unfold drop at h2
    simp only [Nat.reduceAdd] at h2
    omega
  have hsize : 3≤rowLength n 2 := by
    have hh := (board_rows n 2 2).mp (mem_board.mpr (by norm_num [weight]; omega))
    omega
  by_contra hbad
  have hstrip : (Y.filter (fun p => p.2<3)).card=rowLength n 2+1 := by omega
  have hrest : (restrictedCover n Y 0 3).card=g (n/27) := by omega
  -- the strip is at equality, so `Y` covers the strip board, of type H (paper §5)
  have hS := strip_cover_at_equality (by omega) hY hstrip
  have hshape := shape_H (by omega : 256≤n) (by omega)
  have hout : (3,rowLength n 2-2)∈transpose (stripBoard n) := by
    rw [mem_transpose,stripBoard_row (by decide),board_rows,hl3]
    omega
  have hchosen := double_cap_crossing (transpose_cover hS) (by omega : 2≤rowLength n 2) hshape
    (by simpa only [transpose_column_card] using hstrip) hout
  rw [mem_transpose] at hchosen
  have hcutrow0 : rowLength (n/27) 0=rowLength n 3 := by
    have hh := rowLength_cut n 0 3 0
    simpa using hh
  have hcutrow1 : rowLength (n/27) 1=rowLength n 4 := by
    have hh := rowLength_cut n 0 3 1
    simpa using hh
  have h3 := head121_221_tail hn h1 h2
  have h34 : rowLength n 4+2=rowLength n 3 := by
    have hm := rowLength_mono n (b:=3) (c:=4) (by omega)
    unfold drop at h3
    simp only [Nat.reduceAdd] at h3
    omega
  have hdead := drop_two_dead (board_rows (n/27)) (by rw [hcutrow0,hcutrow1]; exact h34)
  have hcoord : rowLength (n/27) 0-1=rowLength n 2-2 := by rw [hcutrow0,hl3]; omega
  have hselected : (rowLength (n/27) 0-1,0)∈restrictedCover n Y 0 3 := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,?_⟩
    · apply (shift_mem_board n 0 3 _).mp
      simpa only [shift,Nat.add_zero,Nat.zero_add,hcoord] using hY.1 hchosen
    · simpa only [shift,Nat.add_zero,Nat.zero_add,hcoord] using hchosen
  have hdeleted := erase_cornerless (by simpa using restricted_isCover hY 0 3) hdead
  have hlower := hg.2 _ hdeleted
  have hcard := Finset.card_erase_add_one hselected
  omega

theorem head121_221_lower {n : ℕ} {Y : Finset Point}
    (hn : 6912≤n) (hY : IsCover (board n) Y) (hg : G1At (n/27))
    (h1 : drop n 1=2) (h2 : drop n 2=1) : g n≤Y.card := by
  have hh := head121_221_lower_recurrence hn hY hg h1 h2
  have hi := (horizontal_increment hn).2
  omega

#print axioms head121_221_lower_recurrence
#print axioms head121_221_lower
end Erdos168G1
end

-- ===== G1.VerticalBudgetApplication =====
section
namespace Erdos168G1
open Strip Budgets

theorem shape_colSize {n k : ℕ} {kind : CapKind} (hs : HasStripShape (board n) k kind)
    (a : ℕ) (ha : a<3) : colSize n a=k+capExtra kind a := by
  have h1 := hs a ha (colSize n a)
  have h2 := hs a ha (k+capExtra kind a)
  rw [col_mem_iff] at h1 h2
  omega

theorem actual_vertical_budget {n k : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y) (hcost : Y.card+1=g n)
    (hk : 0<k) (kind : CapKind) (hkind : kind=.B ∨ kind=.C)
    (hshape : HasStripShape (board n) k kind) (heq : (Y.filter (fun p => p.1<3)).card=k)
    (hg1 : G1At (n/2)) (hg2 : G1At (n/4)) :
    VB k (selectedColumn Y 0) (selectedColumn Y 1) (selectedColumn Y 2)
      (max3 ((removedColumns n 1 0 : ℤ)-slack n 0)
        ((removedColumns n 1 1 : ℤ)-slack n 1) ((removedColumns n 1 2 : ℤ)-slack n 2))
      (max3 ((removedColumns n 2 0 : ℤ)-slack n 0)
        ((removedColumns n 2 1 : ℤ)-slack n 1) ((removedColumns n 2 2 : ℤ)-slack n 2)) := by
  obtain ⟨hr,hs⟩ := normalized_vertical_balance hY k hk kind hkind hshape heq
  obtain ⟨h1,h2⟩ := same_cover_column_budgets hn hY hcost heq hg1 hg2
  have hd1 := column_candidate_difference n 1 hn (Or.inl rfl)
  have hd2 := column_candidate_difference n 2 hn (Or.inr (Or.inl rfl))
  norm_num at hd1 hd2
  unfold VB
  omega

theorem vb_split {k l mid r a1 b1 c1 a2 b2 c2 : ℤ}
    (h : VB k l mid r (max3 a1 b1 c1) (max3 a2 b2 c2)) :
    r ≤ l ∧ l+mid+r=k ∧ (l < a1 ∨ l < b1 ∨ l < c1) ∧
      (k+1-r ≤ a2 ∨ k+1-r ≤ b2 ∨ k+1-r ≤ c2) := by
  unfold VB max3 at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨h1,h4,?_,?_⟩
  · have : l < max a1 (max b1 c1) := by omega
    simpa only [lt_max_iff] using this
  · have : k+1-r ≤ max a2 (max b2 c2) := by omega
    simpa only [le_max_iff] using this

-- Six universal Presburger branches in one declaration. The process is still
-- bounded externally by the unchanged 60-second / 2-GiB sandbox.
set_option maxHeartbeats 500000 in
theorem vertical_budget_survivors {n k : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y) (hcost : Y.card+1=g n)
    (hk : 0<k) (kind : CapKind) (hkind : kind=.B ∨ kind=.C)
    (hshape : HasStripShape (board n) k kind) (heq : (Y.filter (fun p => p.1<3)).card=k)
    (hg1 : G1At (n/2)) (hg2 : G1At (n/4)) :
    slack n 0=0 ∧ selectedColumn Y 0=selectedColumn Y 2 ∧
    ((k=3*(k/3) ∧ selectedColumn Y 0=k/3 ∧ selectedColumn Y 1=k/3) ∨
     (kind=.C ∧ k=3*(k/3)+1 ∧ selectedColumn Y 0=k/3 ∧ selectedColumn Y 1=k/3+1)) := by
  have hb := actual_vertical_budget hn hY hcost hk kind hkind hshape heq hg1 hg2
  have h0 := shape_colSize hshape 0 (by decide)
  have h1 := shape_colSize hshape 1 (by decide)
  simp only [removedColumns_one,removedColumns_two,
    columnColourCount_formula n 0 0 (by decide),columnColourCount_formula n 0 1 (by decide),
    columnColourCount_formula n 0 2 (by decide),columnColourCount_formula n 1 0 (by decide),
    columnColourCount_formula n 1 1 (by decide),columnColourCount_formula n 1 2 (by decide),h0,h1] at hb
  have hr : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  generalize hd0 : slack n 0=d0 at hb ⊢
  generalize hd1 : slack n 1=d1 at hb
  generalize hd2 : slack n 2=d2 at hb
  generalize hl : selectedColumn Y 0=l at hb ⊢
  generalize hm : selectedColumn Y 1=mid at hb ⊢
  generalize hr' : selectedColumn Y 2=r at hb ⊢
  clear hn hY hcost hk hshape heq hg1 hg2 h0 h1 hd0 hd1 hd2 hl hm hr'
  have hq0 : (k+1+2-0)/3=(k+3)/3 := by omega
  have hq1 : (k+1+2-2)/3=(k+1)/3 := by omega
  have hq2 : (k+1+2-1)/3=(k+2)/3 := by omega
  have hq3 : (k+0+2-1)/3=(k+1)/3 := by omega
  have hq4 : (k+0+2-0)/3=(k+2)/3 := by omega
  have hq5 : (k+0+2-2)/3=k/3 := by omega
  have hd1 : (k+1)/3=k/3+(k%3+1)/3 := by omega
  have hd2 : (k+2)/3=k/3+(k%3+2)/3 := by omega
  have hd3 : (k+3)/3=k/3+1 := by omega
  rcases hkind with rfl | rfl <;> rcases hr with hr | hr | hr
  all_goals
    obtain ⟨h1,h2,h3,h4⟩ := vb_split hb
    clear hb
    norm_num only [capExtra,Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod] at h3 h4
    simp only [hq0,hq1,hq2,hq3,hq4,hq5,hd1,hd2,hd3,hr] at h3 h4
    norm_num only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,Nat.cast_add,Nat.cast_one,Nat.cast_zero] at h3 h4
    simp only [reduceCtorEq,true_and,false_and,or_false]
    clear hq0 hq1 hq2 hq3 hq4 hq5 hd1 hd2 hd3
    rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> omega

#print axioms vertical_budget_survivors
end Erdos168G1
end

-- ===== G1.OriginalVerticalTrace =====
section
namespace Erdos168G1
open Strip Words

theorem vertical_forms_from_actual {n k : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y) (hcost : Y.card+1=g n)
    (hk : 0<k) (kind : CapKind) (hkind : kind=.B ∨ kind=.C)
    (hshape : HasStripShape (board n) k kind) (heq : (Y.filter (fun p => p.1<3)).card=k)
    (hg1 : G1At (n/2)) (hg2 : G1At (n/4)) :
    slack n 0=0 ∧ VerticalForms ((readRows Y 0 k).map asLetter) ∧
      ∀ a∈readRows Y 0 k, Singleton a := by
  obtain ⟨hzero,hbal,hs⟩ := vertical_budget_survivors hn hY hcost hk kind hkind hshape heq hg1 hg2
  have hsingle := original_vertical_singletons hY k hk kind hkind hshape heq hbal
  obtain ⟨hv,hlen,hr,hcount⟩ := normalized_vertical hY k hk kind hkind hshape heq
  have hL := hcount ⟨0,by decide⟩
  have hM := hcount ⟨1,by decide⟩
  have hR := hcount ⟨2,by decide⟩
  norm_num [colLetter] at hL hM hR
  refine ⟨hzero,?_,hsingle⟩
  rcases hkind with hkind | hkind
  · have hm : count .M ((readRows Y 0 k).map asLetter)=count .L ((readRows Y 0 k).map asLetter) := by
      rcases hs with hs | hs
      · omega
      · rw [hkind] at hs
        cases hs.1
    rcases vertical_B_word _ hv hr (by omega) hm with hh | hh
    · exact Or.inl hh
    · exact Or.inr (Or.inr hh)
  · subst kind
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    obtain ⟨hf,hz,hcap⟩ := actual_capped_strip_equality hY m .C hshape (by simpa [capOffset] using heq)
    have hsmall := small_last _ _ (initial_zero_small _ hf) hz
    have hc := cap_legal_read hY (m+1) (by omega) .C (shape_cap hshape)
      (fun i hi => shape_full hshape i m hi (by omega))
    simp only [last_readRows,Nat.zero_add] at hsmall
    simp only [Nat.add_sub_cancel] at hc
    have hm := normalized_cap_C _ _ hsmall hc (by simpa [capOffset] using hcap)
    simp only [Nat.succ_eq_add_one] at hL hM hR hs hv hr
    have hl : last .L ((readRows Y 0 (m+1)).map asLetter)=0 := by
      simp only [readRows,Nat.zero_add,last_asLetter,last_readRows,hm]
      decide
    have hml : count .M ((readRows Y 0 (m+1)).map asLetter)=count .L ((readRows Y 0 (m+1)).map asLetter) ∨
        count .M ((readRows Y 0 (m+1)).map asLetter)=count .L ((readRows Y 0 (m+1)).map asLetter)+1 := by
      rcases hs with hs | hs <;> omega
    rcases vertical_C_word _ hv hl hr (by omega) hml with hh | hh
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)

theorem singleton_L_bit (a : Mask) (ha : Singleton a) :
    bit a 0=true ↔ asLetter a=Words.Letter.L := by
  have ht : ∀ a : Mask, Singleton a → (bit a 0=true ↔ asLetter a=Words.Letter.L) := by decide
  exact ht a ha

theorem raw_vertical_trace {Y : Finset Point} {k : ℕ} (hk : 4≤k)
    (hforms : VerticalForms ((readRows Y 0 k).map asLetter))
    (hsmall : ∀ a∈readRows Y 0 k, Singleton a) :
    (0,0)∉Y ∧ (((0,1)∈Y ∧ (0,2)∉Y) ∨ ((0,1)∉Y ∧ (0,2)∈Y)) ∧ (0,3)∉Y := by
  have hlen : 4≤((readRows Y 0 k).map asLetter).length := by rw [List.length_map,readRows_length]; exact hk
  obtain ⟨ht,h3⟩ := vertical_forms_trace _ hforms hlen
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hk
  have he : k=m+4 := by omega
  rw [he] at ht h3 hsmall
  simp only [readRows,Nat.zero_add,Nat.reduceAdd,List.map_cons,List.take_succ_cons,List.take_zero,
    List.cons.injEq,List.getElem?_cons_succ,List.getElem?_cons_zero] at ht h3
  have hs0 : Singleton (readMask Y 0) := hsmall _ (by simp [readRows])
  have hs1 : Singleton (readMask Y 1) := hsmall _ (by simp [readRows])
  have hs2 : Singleton (readMask Y 2) := hsmall _ (by simp [readRows])
  have hs3 : Singleton (readMask Y 3) := hsmall _ (by simp [readRows])
  have hbit (b : ℕ) (hs : Singleton (readMask Y b)) : (0,b)∈Y ↔ asLetter (readMask Y b)=.L := by
    have hh := singleton_L_bit (readMask Y b) hs
    rw [readMask_bit Y b ⟨0,by decide⟩] at hh
    simpa only [decide_eq_true_eq] using hh
  rw [hbit 0 hs0,hbit 1 hs1,hbit 2 hs2,hbit 3 hs3]
  rcases ht with ht | ht <;> simp_all

/-- SAME original-cover trace; no choice of a different optimum is made. -/
theorem first_failure_vertical_trace {n : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y) (hfail : Y.card<g n)
    (hg1 : G1At (n/2)) (hg2 : G1At (n/4)) (hg3 : G1At (n/8)) :
    slack n 0=0 ∧ (0,0)∉Y ∧
      (((0,1)∈Y ∧ (0,2)∉Y) ∨ ((0,1)∉Y ∧ (0,2)∈Y)) ∧ (0,3)∉Y := by
  obtain ⟨k,hk,h0,h2,hsh,hcost,hrest,heq,hinc⟩ := vertical_failure hn hY hfail hg3
  have hk4 : 4≤k := by
    have hp := (col_mem_iff n 2 3).mp (mem_board.mpr (by norm_num [weight]; omega))
    omega
  rcases hsh with hsh | hsh
  · obtain ⟨hzero,hforms,hsingle⟩ := vertical_forms_from_actual hn hY hcost hk .B (Or.inl rfl) hsh heq hg1 hg2
    exact ⟨hzero,raw_vertical_trace hk4 hforms hsingle⟩
  · obtain ⟨hzero,hforms,hsingle⟩ := vertical_forms_from_actual hn hY hcost hk .C (Or.inr rfl) hsh heq hg1 hg2
    exact ⟨hzero,raw_vertical_trace hk4 hforms hsingle⟩

#print axioms first_failure_vertical_trace
end Erdos168G1
end

-- ===== G1.CrossingExhaustion =====
section
namespace Erdos168G1
open Strip Words

/-- Equality in the crossing injection determines every selected fourth-row point. -/
theorem horizontal_crossing_exhaustion {D Y : Finset Point} (hY : IsCover D Y)
    {n : ℕ} {kind : CapKind} (hn : 2≤n)
    (hs : HasStripShape (transpose D) n kind)
    (he : (Y.filter (fun p => p.2<3)).card=n+capOffset kind)
    (hv : Valid (horizontalWord Y n))
    (hrow : ∀ a, a+2<n → (a,3)∈D)
    (heq : selectedRow Y 3+first .M (horizontalWord Y n)+last .M (horizontalWord Y n)=
      count .M (horizontalWord Y n))
    (a : ℕ) (ha : (a,3)∈Y) : (horizontalWord Y n)[a+1]?=some .M := by
  let I := internalPositions .M (horizontalWord Y n)
  let f : ℕ → Point := fun i => (i-1,3)
  have hlen := horizontalWord_length Y n
  have hc := internal_positions_card .M (horizontalWord Y n) (by omega)
  have hI : I.card=selectedRow Y 3 := by
    dsimp only [I]
    omega
  have hsub : I.image f ⊆ Y.filter (fun p => p.2=3) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hp,h0,h1⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,hm⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨horizontal_internal_M_forced hY (by omega) hs he hv
      i h0 (by omega) hm (hrow (i-1) (by omega)),rfl⟩
  have hinj : Set.InjOn f (↑I : Set ℕ) := by
    intro i hi j hj hh
    have hi0 := (Finset.mem_filter.mp hi).2.1
    have hj0 := (Finset.mem_filter.mp hj).2.1
    have hx := congrArg Prod.fst hh
    dsimp only [f] at hx
    omega
  have hcard : (I.image f).card=(Y.filter (fun p => p.2=3)).card := by
    rw [Finset.card_image_of_injOn hinj,hI]
    rfl
  have hall : I.image f=Y.filter (fun p => p.2=3) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hp : (a,3)∈I.image f := by rw [hall]; exact Finset.mem_filter.mpr ⟨ha,rfl⟩
  obtain ⟨i,hi,hia⟩ := Finset.mem_image.mp hp
  obtain ⟨hp,h0,_⟩ := Finset.mem_filter.mp hi
  obtain ⟨_,hm⟩ := Finset.mem_filter.mp hp
  have hx := congrArg Prod.fst hia
  dsimp only [f] at hx
  have hei : i=a+1 := by omega
  simpa only [hei] using hm

#print axioms horizontal_crossing_exhaustion
end Erdos168G1
end

-- ===== G1.HorizontalPeriodicTrace =====
section
namespace Erdos168G1
open Strip Words

theorem blockPower_M (q j : ℕ) (hj : j<q) :
    (blockPower q)[3*j+2]?=some .M := by
  induction q generalizing j with
  | zero => omega
  | succ q ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hh := ih j (by omega)
      have he : 3*(j+1)+2=(3*j+2)+1+1+1 := by omega
      simpa only [Nat.succ_eq_add_one,blockPower,he,List.getElem?_cons_succ] using hh

theorem blockPower_M_mod (q i : ℕ) (hi : i<3*q) (hm : i%3=2) :
    (blockPower q)[i]?=some .M := by
  have he : i=3*(i/3)+2 := by omega
  have hh := blockPower_M q (i/3) (by omega)
  simpa only [←he] using hh

theorem periodic_M_forced {n len q : ℕ} {D Y : Finset Point} {kind : CapKind}
    (hY : IsCover D Y) (hD : ∀ a, (a,3)∈board n → (a,3)∈D) (hlen : 2≤len)
    (hs : HasStripShape (transpose D) len kind)
    (he : (Y.filter (fun p => p.2<3)).card=len+capOffset kind)
    (hv : Valid (horizontalWord Y len)) (hl3 : rowLength n 3+2=len)
    (tail : List Words.Letter) (hw : horizontalWord Y len=blockPower q++tail)
    (hwidth : rowLength n 3≤3*q+1) :
    ∀ a, (a,3)∈board n → a%3=1 → (a,3)∈Y := by
  intro a ha hcol
  have ha' := (board_rows n a 3).mp ha
  have hi : a+1<3*q := by omega
  have hm : (horizontalWord Y len)[a+1]?=some .M := by
    rw [hw,List.getElem?_append_left (by rw [Words.blockPower_length]; exact hi)]
    exact blockPower_M_mod q (a+1) hi (by omega)
  have hh := horizontal_internal_M_forced hY (by omega) hs he hv (a+1)
    (by omega) (by omega) hm (by simpa only [Nat.add_sub_cancel] using hD a ha)
  simpa only [Nat.add_sub_cancel] using hh

theorem initial_M_periodic_forced {n len q : ℕ} {D Y : Finset Point} {kind : CapKind}
    (hY : IsCover D Y) (hD : ∀ a, (a,3)∈board n → (a,3)∈D) (hlen : 2≤len)
    (hs : HasStripShape (transpose D) len kind)
    (he : (Y.filter (fun p => p.2<3)).card=len+capOffset kind)
    (hv : Valid (horizontalWord Y len)) (hl3 : rowLength n 3+2=len)
    (tail : List Words.Letter) (hw : horizontalWord Y len=.M::(blockPower q++tail))
    (hwidth : rowLength n 3≤3*q+2) :
    ∀ a, (a,3)∈board n → a%3=2 → (a,3)∈Y := by
  intro a ha hcol
  have ha' := (board_rows n a 3).mp ha
  have hi : a<3*q := by omega
  have hm : (horizontalWord Y len)[a+1]?=some .M := by
    rw [hw,List.getElem?_cons_succ,List.getElem?_append_left (by rw [Words.blockPower_length]; exact hi)]
    exact blockPower_M_mod q a hi hcol
  have hh := horizontal_internal_M_forced hY (by omega) hs he hv (a+1)
    (by omega) (by omega) hm (by simpa only [Nat.add_sub_cancel] using hD a ha)
  simpa only [Nat.add_sub_cancel] using hh

theorem row3_colour_to_restriction {n c : ℕ} {Y : Finset Point}
    (hrow : ∀ a, (a,3)∈board n → a%3=c → (a,3)∈Y) :
    ∀ p∈board (n/27), p.2=0 → colour p=c → p∈restrictedCover n Y 0 3 := by
  intro p hp hy hc
  obtain ⟨a,b⟩ := p
  dsimp only at hy
  subst b
  have ha : (a,3)∈board n := by
    have hh := (shift_mem_board n 0 3 (a,0)).mpr (by simpa using hp)
    simpa only [shift,Nat.add_zero,Nat.zero_add] using hh
  have hcol : a%3=c := by simpa only [colour,Nat.mul_zero,Nat.add_zero] using hc
  apply Finset.mem_filter.mpr
  exact ⟨by simpa using hp,by simpa only [shift,Nat.add_zero,Nat.zero_add] using hrow a ha hcol⟩

#print axioms periodic_M_forced
#print axioms initial_M_periodic_forced
end Erdos168G1
end
