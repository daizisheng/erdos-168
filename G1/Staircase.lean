import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! Modules merged into one file (to cut import overhead): BottomColour, Board, UpperCovers, RowGeometry, Restrictions, RowDrops, ColourCounts, ShiftGeometry, ExtendedDrops, BudgetTables, FirstFailure, Thresholds, RealCutoff. -/

-- ===== G1.BottomColour =====
section
/-!
Paper Lemma 4.4 (`lem:bottom`), the bottom-colour inequality `|Y| ≥ N_c − |P⁰_c ∖ Y|`.
For each point `p = (a,b)` of colour `c` with `b ≥ 1`, the corner `K(a,b-1)` contains `p`
and two points of the other colours below it; these corners are pairwise disjoint and avoid
row `0`. `ownerImage` sends `p` to a point of `Y` in its corner (to `p` itself if `p ∈ Y`),
and is injective on the colour class minus the missed bottom points.
-/
namespace Erdos168G1

abbrev Point := ℕ × ℕ

def colour (p : Point) : ℕ := (p.1 + 2 * p.2) % 3

def IsCover (D Y : Finset Point) : Prop :=
  Y ⊆ D ∧ ∀ a b, (a,b) ∈ D → (a+1,b) ∈ D → (a,b+1) ∈ D →
    (a,b) ∈ Y ∨ (a+1,b) ∈ Y ∨ (a,b+1) ∈ Y

def HasLowerPairs (D : Finset Point) : Prop :=
  ∀ p ∈ D, 0 < p.2 → (p.1,p.2-1) ∈ D ∧ (p.1+1,p.2-1) ∈ D

def colourPoints (D : Finset Point) (c : ℕ) : Finset Point :=
  D.filter (fun p => colour p = c)

def missedBottom (D Y : Finset Point) (c : ℕ) : Finset Point :=
  (colourPoints D c).filter (fun p => p.2 = 0 ∧ p ∉ Y)

def ownerImage (Y : Finset Point) (p : Point) : Point :=
  if p ∈ Y then p else
  if (p.1,p.2-1) ∈ Y then (p.1,p.2-1) else (p.1+1,p.2-1)

lemma ownerImage_mem {D Y : Finset Point} (hpair : HasLowerPairs D)
    (hc : IsCover D Y) {p : Point} (hp : p ∈ D)
    (hb : p.2 = 0 → p ∈ Y) : ownerImage Y p ∈ Y := by
  by_cases hy : p ∈ Y
  · simpa [ownerImage, hy]
  have hpos : 0 < p.2 := by
    by_contra h
    exact hy (hb (by omega))
  obtain ⟨hs, he⟩ := hpair p hp hpos
  have hn : (p.1, p.2-1+1) ∈ D := by simpa [Nat.sub_add_cancel hpos] using hp
  have hit := hc.2 p.1 (p.2-1) hs he hn
  have hy' : (p.1,p.2-1+1) ∉ Y := by simpa [Nat.sub_add_cancel hpos] using hy
  by_cases hs' : (p.1,p.2-1) ∈ Y
  · simpa [ownerImage, hy, hs']
  · simp only [ownerImage, if_neg hy, if_neg hs']
    exact hit.resolve_left hs' |>.resolve_right hy'

lemma ownerImage_injective_on_colour {D Y : Finset Point} {c : ℕ} :
    Set.InjOn (ownerImage Y)
      ↑((colourPoints D c) \ missedBottom D Y c) := by
  intro p hp q hq heq
  have hpc : colour p = c := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have hqc : colour q = c := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
  have hp0 : p.2 = 0 → p ∈ Y := by
    intro hb
    by_contra hy
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hb, hy⟩)
  have hq0 : q.2 = 0 → q ∈ Y := by
    intro hb
    by_contra hy
    exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, hb, hy⟩)
  have hpPos : p ∉ Y → 0 < p.2 := by
    intro hy
    have := mt hp0 hy
    omega
  have hqPos : q ∉ Y → 0 < q.2 := by
    intro hy
    have := mt hq0 hy
    omega
  unfold ownerImage at heq
  split_ifs at heq with hpy hps hqy hqs <;>
    (try have hpp : 0 < p.2 := hpPos (by assumption)) <;>
    (try have hqp : 0 < q.2 := hqPos (by assumption)) <;>
    have hx := congrArg Prod.fst heq <;>
    have hy := congrArg Prod.snd heq <;>
    simp only [Prod.fst, Prod.snd] at hx hy <;>
    simp only [colour] at hpc hqc <;>
    apply Prod.ext <;> omega

/-- Paper Lemma 4.4 (`lem:bottom`): `N_c − |P⁰_c ∖ Y| ≤ |Y|`. -/
theorem bottom_colour_budget {D Y : Finset Point} (hpair : HasLowerPairs D)
    (hc : IsCover D Y) (c : ℕ) :
    (colourPoints D c).card - (missedBottom D Y c).card ≤ Y.card := by
  have hinj := @ownerImage_injective_on_colour D Y c
  have hmap : Set.MapsTo (ownerImage Y)
      ↑((colourPoints D c) \ missedBottom D Y c) ↑Y := by
    intro p hp
    obtain ⟨hcol, hnot⟩ := Finset.mem_sdiff.mp hp
    have hpD := (Finset.mem_filter.mp hcol).1
    apply ownerImage_mem hpair hc hpD
    intro hb
    by_contra hy
    exact hnot (Finset.mem_filter.mpr ⟨hcol, hb, hy⟩)
  have h := Finset.card_le_card_of_injOn (ownerImage Y) hmap hinj
  have hsub : missedBottom D Y c ⊆ colourPoints D c := Finset.filter_subset _ _
  simpa only [Finset.card_sdiff_of_subset hsub] using h

/-- Paper Lemma 4.4, last sentence: if `Y ⊇ P⁰_c` then `N_c ≤ |Y|`. -/
theorem whole_bottom_colour_budget {D Y : Finset Point} (hpair : HasLowerPairs D)
    (hc : IsCover D Y) (c : ℕ)
    (hbottom : ∀ p ∈ D, p.2 = 0 → colour p = c → p ∈ Y) :
    (colourPoints D c).card ≤ Y.card := by
  have hempty : missedBottom D Y c = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp, hb, hy⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpD, hpC⟩ := Finset.mem_filter.mp hp
    exact hy (hbottom p hpD hb hpC)
  simpa only [hempty, Finset.card_empty, Nat.sub_zero] using bottom_colour_budget hpair hc c

#print axioms bottom_colour_budget
#print axioms whole_bottom_colour_budget
end Erdos168G1
end

-- ===== G1.Board =====
section
/-! The ORIGINAL UP-corner board. Integer cutoffs suffice because all
point weights are integers; the real-cutoff bridge is a separate module. -/
namespace Erdos168G1

def weight (p : Point) : ℕ := 2 ^ p.1 * 3 ^ p.2

def board (n : ℕ) : Finset Point :=
  ((Finset.range (Nat.log 2 n + 1)).product
    (Finset.range (Nat.log 3 n + 1))).filter (fun p => weight p ≤ n)

@[simp] theorem mem_board {n : ℕ} {p : Point} :
    p ∈ board n ↔ weight p ≤ n := by
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).2
  · intro hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hp⟩
    · apply Finset.mem_range.mpr
      have h : 2 ^ p.1 ≤ n :=
        le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hp
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) h)
    · apply Finset.mem_range.mpr
      have h : 3 ^ p.2 ≤ n :=
        le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hp
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) h)

theorem board_lower_pairs (n : ℕ) : HasLowerPairs (board n) := by
  intro p hp hb
  obtain ⟨a, b⟩ := p
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  simp only [mem_board, weight, Nat.pow_succ, Nat.succ_eq_add_one,
    Nat.add_sub_cancel] at hp ⊢
  constructor <;> nlinarith [Nat.zero_le (2^a * 3^b)]

theorem board_mono {n n' : ℕ} (h : n ≤ n') : board n ⊆ board n' := by
  intro p hp
  exact mem_board.mpr ((mem_board.mp hp).trans h)

theorem original_bottom_colour_budget (n : ℕ) {Y : Finset Point}
    (hc : IsCover (board n) Y) (c : ℕ) :
    (colourPoints (board n) c).card -
      (missedBottom (board n) Y c).card ≤ Y.card :=
  bottom_colour_budget (board_lower_pairs n) hc c

theorem original_whole_bottom_colour_budget (n : ℕ) {Y : Finset Point}
    (hc : IsCover (board n) Y) (c : ℕ)
    (hb : ∀ p ∈ board n, p.2 = 0 → colour p = c → p ∈ Y) :
    (colourPoints (board n) c).card ≤ Y.card :=
  whole_bottom_colour_budget (board_lower_pairs n) hc c hb

theorem colour_cover (D : Finset Point) (c : ℕ) (hc : c < 3) :
    IsCover D (colourPoints D c) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro a b ha he hn
  have h : colour (a,b) = c ∨ colour (a+1,b) = c ∨ colour (a,b+1) = c := by
    simp only [colour]
    omega
  rcases h with h | h | h
  · exact Or.inl (Finset.mem_filter.mpr ⟨ha, h⟩)
  · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨he, h⟩))
  · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hn, h⟩))

def rowLength (n b : ℕ) : ℕ := ((board n).filter (fun p => p.2 = b)).card
def drop (n b : ℕ) : ℕ := rowLength n b - rowLength n (b+1)

/-- Exactly the correction in the frozen G1 statement, not an optimized DP value. -/
def gamma (n c : ℕ) : ℕ :=
  if drop n 0 = 2 then
    if c = (rowLength n 0 - 1) % 3 then 1 else 0
  else if drop n 0 = 1 ∧ drop n 1 = 2 ∧ drop n 2 = 2 then
    if c = rowLength n 0 % 3 then 1 else 0
  else 0

def candidate (n c : ℕ) : ℕ := (colourPoints (board n) c).card - gamma n c
def g (n : ℕ) : ℕ := min (candidate n 0) (min (candidate n 1) (candidate n 2))

/-- Equality to the ORIGINAL cover number, written without a noncomputable minimizer. -/
def G1At (n : ℕ) : Prop :=
  (∃ Y, IsCover (board n) Y ∧ Y.card = g n) ∧
  ∀ Y, IsCover (board n) Y → g n ≤ Y.card

#print axioms original_bottom_colour_budget
#print axioms original_whole_bottom_colour_budget
#print axioms colour_cover
end Erdos168G1
end

-- ===== G1.UpperCovers =====
section
namespace Erdos168G1

/-- A coordinate-exact row description: no convex-hull substitution. -/
def Rows (D : Finset Point) (l : ℕ → ℕ) : Prop :=
  ∀ a b, (a,b) ∈ D ↔ a < l b

def Cornerless (D : Finset Point) (p : Point) : Prop :=
  ∀ a b, (a,b) ∈ D → (a+1,b) ∈ D → (a,b+1) ∈ D →
    p ≠ (a,b) ∧ p ≠ (a+1,b) ∧ p ≠ (a,b+1)

theorem erase_cornerless {D Y : Finset Point} {p : Point}
    (hc : IsCover D Y) (hp : Cornerless D p) : IsCover D (Y.erase p) := by
  refine ⟨(Finset.erase_subset _ _).trans hc.1, ?_⟩
  intro a b ha he hn
  obtain ⟨h0, h1, h2⟩ := hp a b ha he hn
  rcases hc.2 a b ha he hn with h | h | h
  · exact Or.inl (Finset.mem_erase.mpr ⟨Ne.symm h0, h⟩)
  · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨Ne.symm h1, h⟩))
  · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨Ne.symm h2, h⟩))

theorem drop_two_dead {D : Finset Point} {l : ℕ → ℕ}
    (hrows : Rows D l) (h : l 1 + 2 = l 0) :
    Cornerless D (l 0-1,0) := by
  intro a b ha he hn
  have hae := (hrows (a+1) b).mp he
  have han := (hrows a (b+1)).mp hn
  constructor
  · intro eq
    have h0 := congrArg Prod.fst eq
    have h1 := congrArg Prod.snd eq
    simp only at h0 h1
    subst b
    change a < l 1 at han
    omega
  constructor
  · intro eq
    have h0 := congrArg Prod.fst eq
    have h1 := congrArg Prod.snd eq
    simp only at h0 h1
    subst b
    change a < l 1 at han
    omega
  · intro eq
    have := congrArg Prod.snd eq
    simp only at this
    omega

theorem dead_colour_upper {D : Finset Point} {l : ℕ → ℕ}
    (hrows : Rows D l) (h : l 1 + 2 = l 0) :
    ∃ Y, IsCover D Y ∧
      Y.card + 1 = (colourPoints D ((l 0 - 1) % 3)).card := by
  let p : Point := (l 0-1,0)
  let c := (l 0-1)%3
  have hpD : p ∈ D := (hrows _ _).mpr (by omega)
  have hpC : p ∈ colourPoints D c := by
    apply Finset.mem_filter.mpr
    exact ⟨hpD, by simp [p,c,colour]⟩
  refine ⟨(colourPoints D c).erase p,
    erase_cornerless (colour_cover D c (Nat.mod_lt _ (by decide)))
      (drop_two_dead hrows h), ?_⟩
  exact Finset.card_erase_add_one hpC

def removed122 (n : ℕ) : Finset Point := {(n,0),(n+1,1),(n-1,2)}
def added122 (n : ℕ) : Finset Point := {(n+1,0),(n-1,1)}
def repair122 (D : Finset Point) (n : ℕ) : Finset Point :=
  (colourPoints D (n%3) \ removed122 n) ∪ added122 n

theorem repair122_cover {D : Finset Point} {l : ℕ → ℕ} {n : ℕ}
    (hn : 2 ≤ n) (hrows : Rows D l)
    (h0 : l 0 = n+3) (h1 : l 1 = n+2)
    (h2 : l 2 = n) (h3 : l 3 = n-2) :
    IsCover D (repair122 D n) := by
  have hadded : added122 n ⊆ D := by
    intro p hp
    simp only [added122, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact (hrows _ _).mpr (by omega)
    · exact (hrows _ _).mpr (by omega)
  refine ⟨Finset.union_subset
    ((Finset.sdiff_subset).trans (Finset.filter_subset _ _)) hadded, ?_⟩
  intro a b ha he hh
  have har := (hrows a b).mp ha
  have her := (hrows (a+1) b).mp he
  have hhr := (hrows a (b+1)).mp hh
  have hc := (colour_cover D (n%3) (Nat.mod_lt _ (by decide))).2 a b ha he hh
  have keep {p : Point} (hp : p ∈ colourPoints D (n%3))
      (hr : p ∉ removed122 n) : p ∈ repair122 D n :=
    Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,hr⟩)
  have add {p : Point} (hp : p ∈ added122 n) : p ∈ repair122 D n :=
    Finset.mem_union_right _ hp
  rcases hc with hc | hc | hc
  · by_cases hr : (a,b) ∈ removed122 n
    · simp only [removed122, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hr
      rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · right; left; apply add; simp [added122]
      · change n+1 < l 2 at hhr; omega
      · change n-1 < l 3 at hhr; omega
    · exact Or.inl (keep hc hr)
  · by_cases hr : (a+1,b) ∈ removed122 n
    · simp only [removed122, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hr
      rcases hr with ⟨heq,rfl⟩ | ⟨heq,rfl⟩ | ⟨heq,rfl⟩
      · right; right; apply add
        have : a = n-1 := by omega
        simp [added122,this]
      · change a < l 2 at hhr; omega
      · change a < l 3 at hhr; omega
    · exact Or.inr (Or.inl (keep hc hr))
  · by_cases hr : (a,b+1) ∈ removed122 n
    · simp only [removed122, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hr
      rcases hr with ⟨heq,hb⟩ | ⟨heq,hb⟩ | ⟨heq,hb⟩
      · omega
      · have hb' : b = 0 := by omega
        left; apply add; simp [added122,heq,hb']
      · have hb' : b = 1 := by omega
        left; apply add; simp [added122,heq,hb']
    · exact Or.inr (Or.inr (keep hc hr))

theorem repair122_card {D : Finset Point} {l : ℕ → ℕ} {n : ℕ}
    (hn : 2 ≤ n) (hrows : Rows D l)
    (h0 : l 0 = n+3) (h1 : l 1 = n+2) (h2 : l 2 = n) :
    (repair122 D n).card + 1 = (colourPoints D (n%3)).card := by
  have hremove : removed122 n ⊆ colourPoints D (n%3) := by
    intro p hp
    simp only [removed122, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> apply Finset.mem_filter.mpr
    · exact ⟨(hrows _ _).mpr (by omega), by simp [colour]⟩
    · exact ⟨(hrows _ _).mpr (by omega), by simp only [colour]; omega⟩
    · exact ⟨(hrows _ _).mpr (by omega), by simp only [colour]; omega⟩
  have hdis : Disjoint (colourPoints D (n%3) \ removed122 n) (added122 n) := by
    apply Finset.disjoint_left.mpr
    intro p hp hpa
    have hpc := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    simp only [added122, Finset.mem_insert, Finset.mem_singleton] at hpa
    rcases hpa with rfl | rfl <;> simp only [colour] at hpc <;> omega
  have hr : (removed122 n).card = 3 := by
    simp [removed122, show n ≠ n-1 by omega]
  have ha : (added122 n).card = 2 := by simp [added122]
  have hc := Finset.card_le_card hremove
  unfold repair122
  rw [Finset.card_union_of_disjoint hdis, Finset.card_sdiff_of_subset hremove, hr, ha]
  omega

#print axioms dead_colour_upper
#print axioms repair122_cover
#print axioms repair122_card
end Erdos168G1
end

-- ===== G1.RowGeometry =====
section
namespace Erdos168G1

def rowSize (n b : ℕ) : ℕ :=
  if n / 3^b = 0 then 0 else Nat.log 2 (n / 3^b) + 1

theorem row_mem_iff (n a b : ℕ) : (a,b) ∈ board n ↔ a < rowSize n b := by
  rw [mem_board]
  change 2^a * 3^b ≤ n ↔ a < rowSize n b
  rw [← Nat.le_div_iff_mul_le (by positivity : 0 < 3^b)]
  unfold rowSize
  split_ifs with h
  · rw [h]
    have : 0 < 2^a := by positivity
    omega
  · exact (Nat.le_log_iff_pow_le (by decide) h).symm.trans (by omega)

theorem rowLength_eq_size (n b : ℕ) : rowLength n b = rowSize n b := by
  have heq : (board n).filter (fun p => p.2 = b) =
      (Finset.range (rowSize n b)).image (fun a => (a,b)) := by
    ext p
    obtain ⟨a,c⟩ := p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨hp,rfl⟩
      exact ⟨a, (row_mem_iff n _ _).mp hp, rfl, rfl⟩
    · rintro ⟨a',ha,heq,hb⟩
      subst a'; subst c
      exact ⟨(row_mem_iff n _ _).mpr ha, rfl⟩
  unfold rowLength
  rw [heq, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a a' h
    exact congrArg Prod.fst h

theorem board_rows (n : ℕ) : Rows (board n) (rowLength n) := by
  intro a b
  rw [rowLength_eq_size]
  exact row_mem_iff n a b

theorem candidate_upper (n c : ℕ) (hc : c < 3) :
    ∃ Y, IsCover (board n) Y ∧ Y.card = candidate n c := by
  unfold candidate gamma
  split_ifs with hd hc'
  · subst c
    have heq : rowLength n 1 + 2 = rowLength n 0 := by
      simp only [drop, Nat.reduceAdd] at hd
      omega
    obtain ⟨Y,hY,hcard⟩ := dead_colour_upper (board_rows n) heq
    exact ⟨Y,hY,by omega⟩
  · exact ⟨colourPoints (board n) c, colour_cover _ c hc, by omega⟩
  · rename_i hhead hcolour
    obtain ⟨h0,h1,h2⟩ := hhead
    simp only [drop, Nat.reduceAdd] at h0 h1 h2
    have hn : 2 ≤ rowLength n 2 := by omega
    have hl0 : rowLength n 0 = rowLength n 2 + 3 := by omega
    have hl1 : rowLength n 1 = rowLength n 2 + 2 := by omega
    have hl3 : rowLength n 3 = rowLength n 2 - 2 := by omega
    have hc' : c = rowLength n 2 % 3 := by omega
    rw [hc']
    refine ⟨repair122 (board n) (rowLength n 2),
      repair122_cover hn (board_rows n) hl0 hl1 rfl hl3, ?_⟩
    have := repair122_card hn (board_rows n) hl0 hl1 rfl
    omega
  · exact ⟨colourPoints (board n) c, colour_cover _ c hc, by omega⟩
  · exact ⟨colourPoints (board n) c, colour_cover _ c hc, by omega⟩

/-- Full explicit upper bound, for ALL integer cutoffs, including both repairs. -/
theorem g_upper (n : ℕ) : ∃ Y, IsCover (board n) Y ∧ Y.card = g n := by
  unfold g
  by_cases h0 : candidate n 0 ≤ min (candidate n 1) (candidate n 2)
  · rw [min_eq_left h0]
    exact candidate_upper n 0 (by decide)
  · rw [min_eq_right (by omega : min (candidate n 1) (candidate n 2) ≤ candidate n 0)]
    by_cases h1 : candidate n 1 ≤ candidate n 2
    · rw [min_eq_left h1]
      exact candidate_upper n 1 (by decide)
    · rw [min_eq_right (by omega : candidate n 2 ≤ candidate n 1)]
      exact candidate_upper n 2 (by decide)

#print axioms g_upper
end Erdos168G1
end

-- ===== G1.Restrictions =====
section
namespace Erdos168G1

def shift (x y : ℕ) (p : Point) : Point := (p.1+x,p.2+y)

theorem shift_weight (x y : ℕ) (p : Point) :
    weight (shift x y p) = weight p * (2^x * 3^y) := by
  simp only [weight, shift, Nat.pow_add]
  ring

theorem shift_mem_board (n x y : ℕ) (p : Point) :
    shift x y p ∈ board n ↔ p ∈ board (n / (2^x*3^y)) := by
  rw [mem_board, shift_weight, mem_board,
    Nat.le_div_iff_mul_le (by positivity : 0 < 2^x*3^y)]

def restrictedCover (n : ℕ) (Y : Finset Point) (x y : ℕ) : Finset Point :=
  (board (n / (2^x*3^y))).filter (fun p => shift x y p ∈ Y)

theorem restricted_isCover {n : ℕ} {Y : Finset Point}
    (hY : IsCover (board n) Y) (x y : ℕ) :
    IsCover (board (n / (2^x*3^y))) (restrictedCover n Y x y) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro a b ha he hn
  have ha' := (shift_mem_board n x y (a,b)).mpr ha
  have he' := (shift_mem_board n x y (a+1,b)).mpr he
  have hn' := (shift_mem_board n x y (a,b+1)).mpr hn
  have h := hY.2 (a+x) (b+y) ha'
    (by simpa only [shift, Nat.add_right_comm] using he')
    (by simpa only [shift, Nat.add_right_comm] using hn')
  rcases h with h | h | h
  · exact Or.inl (Finset.mem_filter.mpr ⟨ha,h⟩)
  · right; left
    apply Finset.mem_filter.mpr
    exact ⟨he,by simpa only [shift, Nat.add_right_comm] using h⟩
  · right; right
    apply Finset.mem_filter.mpr
    exact ⟨hn,by simpa only [shift, Nat.add_right_comm] using h⟩

theorem restricted_card {n : ℕ} {Y : Finset Point}
    (hY : Y ⊆ board n) (x y : ℕ) :
    (restrictedCover n Y x y).card =
      (Y.filter (fun p => x ≤ p.1 ∧ y ≤ p.2)).card := by
  apply Finset.card_bij (fun p _ => shift x y p)
  · intro p hp
    have hy := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨hy,by simp only [shift]; omega⟩
  · intro p hp q hq heq
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    apply Prod.ext <;> simp only [shift] at hx hy <;> omega
  · intro p hp
    obtain ⟨hpY,hpx,hpy⟩ := Finset.mem_filter.mp hp
    have hs : shift x y (p.1-x,p.2-y) = p := by
      apply Prod.ext <;> simp only [shift] <;> omega
    refine ⟨(p.1-x,p.2-y), ?_, hs⟩
    apply Finset.mem_filter.mpr
    refine ⟨(shift_mem_board n x y _).mp ?_, ?_⟩
    · rw [hs]; exact hY hpY
    · rw [hs]; exact hpY

theorem cover_split {n : ℕ} {Y : Finset Point}
    (hY : IsCover (board n) Y) (x y : ℕ) :
    (restrictedCover n Y x y).card +
      (Y.filter (fun p => ¬(x ≤ p.1 ∧ y ≤ p.2))).card = Y.card := by
  rw [restricted_card hY.1]
  exact Finset.card_filter_add_card_filter_not _

theorem lower_from_restriction {n x y : ℕ} {Y : Finset Point}
    (hY : IsCover (board n) Y) (hg : G1At (n/(2^x*3^y))) :
    g (n/(2^x*3^y)) + (Y.filter (fun p => ¬(x ≤ p.1 ∧ y ≤ p.2))).card ≤ Y.card := by
  have hl := hg.2 _ (restricted_isCover hY x y)
  have heq := cover_split hY x y
  omega

theorem shifted_colour (x y : ℕ) (p : Point) :
    colour (shift x y p) = (colour p + x + 2*y) % 3 := by
  simp only [colour,shift]
  omega

#print axioms lower_from_restriction
end Erdos168G1
end

-- ===== G1.RowDrops =====
section
namespace Erdos168G1

theorem row_positive {n b : ℕ} (h : 3^b ≤ n) : 0 < rowLength n b := by
  apply (board_rows n 0 b).mp
  apply mem_board.mpr
  simpa [weight] using h

theorem last_in_row {n b : ℕ} (h : 0 < rowLength n b) :
    2^(rowLength n b-1)*3^b ≤ n := by
  change weight (rowLength n b-1,b) ≤ n
  apply mem_board.mp
  apply (board_rows n _ _).mpr
  omega

theorem first_out_of_row (n b : ℕ) : n < 2^(rowLength n b)*3^b := by
  apply Nat.lt_of_not_ge
  intro h
  have hm : (rowLength n b,b) ∈ board n := mem_board.mpr h
  have := (board_rows n _ _).mp hm
  omega

/-- Floor/ceiling row-drop estimate, proved with integer powers, not logarithmic approximations. -/
theorem row_gap {n b j k : ℕ} (hn : 3^(b+j) ≤ n)
    (hlo : 2^k ≤ 3^j) (hhi : 3^j < 2^(k+1)) :
    rowLength n (b+j)+k ≤ rowLength n b ∧
      rowLength n b ≤ rowLength n (b+j)+k+1 := by
  have hpos := row_positive hn
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hl := last_in_row hpos
  have hu := first_out_of_row n (b+j)
  rw [hr] at hl hu ⊢
  simp only [Nat.succ_sub_one] at hl
  have hlow : 2^(r+k)*3^b ≤ n := by
    calc
      2^(r+k)*3^b = (2^r*3^b)*2^k := by rw [Nat.pow_add]; ring
      _ ≤ (2^r*3^b)*3^j := Nat.mul_le_mul_left _ hlo
      _ = 2^r*3^(b+j) := by rw [Nat.pow_add]; ring
      _ ≤ n := hl
  have hmem := (board_rows n (r+k) b).mp (mem_board.mpr hlow)
  have hhigh : n < 2^(r+1+k+1)*3^b := by
    calc
      n < 2^(r+1)*3^(b+j) := hu
      _ = (2^(r+1)*3^b)*3^j := by rw [Nat.pow_add]; ring
      _ < (2^(r+1)*3^b)*2^(k+1) :=
        Nat.mul_lt_mul_of_pos_left hhi (by positivity)
      _ = 2^(r+1+k+1)*3^b := by rw [show r+1+k+1=(r+1)+(k+1) by omega, Nat.pow_add]; ring
  have hnmem : ¬ (r+1+k+1,b) ∈ board n := by
    intro hp
    have := mem_board.mp hp
    change 2^(r+1+k+1)*3^b ≤ n at this
    omega
  have hh : ¬ r+1+k+1 < rowLength n b := fun h => hnmem ((board_rows n _ _).mpr h)
  omega

theorem first_three_drops {n : ℕ} (hn : 256 ≤ n) :
    (drop n 0=1 ∧ drop n 1=2 ∧ drop n 2=1) ∨
    (drop n 0=1 ∧ drop n 1=2 ∧ drop n 2=2) ∨
    (drop n 0=2 ∧ drop n 1=1 ∧ drop n 2=2) ∨
    (drop n 0=2 ∧ drop n 1=2 ∧ drop n 2=1) := by
  have h01 := row_gap (n:=n) (b:=0) (j:=1) (k:=1) (by norm_num; omega) (by decide) (by decide)
  have h12 := row_gap (n:=n) (b:=1) (j:=1) (k:=1) (by norm_num; omega) (by decide) (by decide)
  have h23 := row_gap (n:=n) (b:=2) (j:=1) (k:=1) (by norm_num; omega) (by decide) (by decide)
  have h02 := row_gap (n:=n) (b:=0) (j:=2) (k:=3) (by norm_num; omega) (by decide) (by decide)
  have h13 := row_gap (n:=n) (b:=1) (j:=2) (k:=3) (by norm_num; omega) (by decide) (by decide)
  have h03 := row_gap (n:=n) (b:=0) (j:=3) (k:=4) (by norm_num; omega) (by decide) (by decide)
  simp only [Nat.reduceAdd] at h01 h12 h23 h02 h13 h03
  unfold drop
  simp only [Nat.reduceAdd]
  omega

#print axioms row_gap
#print axioms first_three_drops
end Erdos168G1
end

-- ===== G1.ColourCounts =====
section
namespace Erdos168G1

def residueCount (n r : ℕ) : ℕ := ((Finset.range n).filter (fun a => a%3=r)).card

theorem residueCount_succ (n r : ℕ) :
    residueCount (n+1) r = residueCount n r + if n%3=r then 1 else 0 := by
  unfold residueCount
  rw [Finset.range_add_one,Finset.filter_insert]
  by_cases hc : n%3=r
  · simp [hc,Finset.mem_filter,Finset.mem_range]
  · simp [hc]

theorem residueCount_formula (n r : ℕ) (hr : r<3) :
    residueCount n r = (n+2-r)/3 := by
  induction n with
  | zero => simp [residueCount]; omega
  | succ n ih =>
    rw [residueCount_succ,ih]
    split_ifs <;> omega

def rowColourCount (n b c : ℕ) : ℕ :=
  ((board n).filter (fun p => p.2=b ∧ colour p=c)).card

theorem rowColourCount_eq (n b c : ℕ) :
    rowColourCount n b c =
      ((Finset.range (rowLength n b)).filter (fun a => (a+2*b)%3=c)).card := by
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨hp,hb,hc⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      have he : (p.1,b)=p := by apply Prod.ext <;> simp_all
      apply (board_rows n _ _).mp
      simpa only [he] using hp
    · simpa only [colour,hb] using hc
  · intro p hp q hq he
    have hb := (Finset.mem_filter.mp hp).2.1
    have hb' := (Finset.mem_filter.mp hq).2.1
    apply Prod.ext he
    omega
  · intro a ha
    obtain ⟨ha,hc⟩ := Finset.mem_filter.mp ha
    refine ⟨(a,b),Finset.mem_filter.mpr ⟨?_,rfl,hc⟩,rfl⟩
    exact (board_rows n _ _).mpr (Finset.mem_range.mp ha)

theorem rowColourCount_formula (n b c : ℕ) (hc : c<3) :
    rowColourCount n b c =
      (rowLength n b+2-((c+3-(2*b)%3)%3))/3 := by
  rw [rowColourCount_eq]
  have he : ((Finset.range (rowLength n b)).filter (fun a => (a+2*b)%3=c)) =
      (Finset.range (rowLength n b)).filter (fun a => a%3=(c+3-(2*b)%3)%3) := by
    ext a
    simp only [Finset.mem_filter]
    have hres : ∀ x y z : Fin 3,
        (x.val+y.val)%3=z.val ↔ x.val=(z.val+3-y.val)%3 := by decide
    rw [Nat.add_mod]
    exact and_congr_right (fun _ => hres
      ⟨a%3,Nat.mod_lt _ (by decide)⟩ ⟨(2*b)%3,Nat.mod_lt _ (by decide)⟩ ⟨c,hc⟩)
  rw [he]
  exact residueCount_formula _ _ (Nat.mod_lt _ (by decide))

#print axioms rowColourCount_formula
end Erdos168G1
end

-- ===== G1.ShiftGeometry =====
section
namespace Erdos168G1

theorem rowLength_mono (n : ℕ) {b c : ℕ} (hbc : b≤c) : rowLength n c≤rowLength n b := by
  by_contra hh
  have hm := (board_rows n (rowLength n b) c).mpr (by omega)
  have hw := mem_board.mp hm
  have hp : 3^b≤3^c := Nat.pow_le_pow_right (by decide) hbc
  have hb : (rowLength n b,b)∈board n := by
    apply mem_board.mpr
    exact (Nat.mul_le_mul_left _ hp).trans hw
  have hc := (board_rows n _ _).mp hb
  omega

theorem rowLength_cut (n x y b : ℕ) :
    rowLength (n/(2^x*3^y)) b = rowLength n (b+y)-x := by
  have he (a : ℕ) : a<rowLength (n/(2^x*3^y)) b ↔ a+x<rowLength n (b+y) := by
    rw [← board_rows,← board_rows]
    exact (shift_mem_board n x y (a,b)).symm
  have h1 := he (rowLength (n/(2^x*3^y)) b)
  have h2 := he (rowLength n (b+y)-x)
  omega

theorem drop_cut (n x y b : ℕ) (hx : x≤rowLength n (b+y+1)) :
    drop (n/(2^x*3^y)) b = drop n (b+y) := by
  have hm := rowLength_mono n (b:=b+y) (c:=b+y+1) (by omega)
  simp only [drop,rowLength_cut]
  have he : b+1+y=b+y+1 := by omega
  rw [he]
  omega

theorem rowLength_div_two (n x b : ℕ) :
    rowLength (n/2^x) b = rowLength n b-x := by
  simpa using rowLength_cut n x 0 b

theorem drop_div_two (n x b : ℕ) (hx : x≤rowLength n (b+1)) :
    drop (n/2^x) b = drop n b := by
  simpa using drop_cut n x 0 b (by simpa using hx)

theorem gamma_column_shift (n x c : ℕ) (hc : c<3)
    (hx : x≤rowLength n 3) (hrow : x<rowLength n 0) :
    gamma (n/2^x) c = gamma n ((c+x)%3) := by
  have hd0 := drop_div_two n x 0 (hx.trans (rowLength_mono n (by decide : 1≤3)))
  have hd1 := drop_div_two n x 1 (hx.trans (rowLength_mono n (by decide : 2≤3)))
  have hd2 := drop_div_two n x 2 hx
  simp only [gamma,hd0,hd1,hd2,rowLength_div_two]
  split_ifs <;> try rfl
  all_goals omega

#print axioms rowLength_cut
#print axioms gamma_column_shift
end Erdos168G1
end

-- ===== G1.ExtendedDrops =====
section
namespace Erdos168G1

def gapFloor : ℕ → ℕ
  | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 6 | 5 => 7 | _ => 0

theorem small_row_gap {n : ℕ} (hn : 6912≤n) (b j : ℕ)
    (hj : 1≤j ∧ j≤5) (hb : b+j≤8) :
    rowLength n (b+j)+gapFloor j≤rowLength n b ∧
    rowLength n b≤rowLength n (b+j)+gapFloor j+1 := by
  have hp : 3^(b+j)≤n := by
    have hh := Nat.pow_le_pow_right (by decide : 1≤3) hb
    norm_num at hh
    omega
  obtain ⟨hj0,hj1⟩ := hj
  interval_cases j <;> apply row_gap hp <;> decide

theorem head122_tail {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2) :
    drop n 3=1 ∧ drop n 4=2 ∧ drop n 5=1 := by
  have h01 := small_row_gap hn 0 1 (by omega) (by omega)
  have h12 := small_row_gap hn 1 1 (by omega) (by omega)
  have h23 := small_row_gap hn 2 1 (by omega) (by omega)
  have h34 := small_row_gap hn 3 1 (by omega) (by omega)
  have h45 := small_row_gap hn 4 1 (by omega) (by omega)
  have h56 := small_row_gap hn 5 1 (by omega) (by omega)
  have h14 := small_row_gap hn 1 3 (by omega) (by omega)
  have h35 := small_row_gap hn 3 2 (by omega) (by omega)
  have h16 := small_row_gap hn 1 5 (by omega) (by omega)
  unfold drop at *
  simp only [Nat.reduceAdd,gapFloor] at *
  omega

theorem head121_221_tail {n : ℕ} (hn : 6912≤n)
    (h1 : drop n 1=2) (h2 : drop n 2=1) : drop n 3=2 := by
  have h23 := small_row_gap hn 2 1 (by omega) (by omega)
  have h34 := small_row_gap hn 3 1 (by omega) (by omega)
  have h24 := small_row_gap hn 2 2 (by omega) (by omega)
  unfold drop at *
  simp only [Nat.reduceAdd,gapFloor] at *
  omega

theorem head212_tail {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2) :
    (drop n 3=1 ∧ drop n 4=2) ∨
    (drop n 3=2 ∧ drop n 4=1 ∧ drop n 5=2 ∧ drop n 6=1) := by
  have h23 := small_row_gap hn 2 1 (by omega) (by omega)
  have h34 := small_row_gap hn 3 1 (by omega) (by omega)
  have h45 := small_row_gap hn 4 1 (by omega) (by omega)
  have h56 := small_row_gap hn 5 1 (by omega) (by omega)
  have h67 := small_row_gap hn 6 1 (by omega) (by omega)
  have h35 := small_row_gap hn 3 2 (by omega) (by omega)
  have h25 := small_row_gap hn 2 3 (by omega) (by omega)
  have h46 := small_row_gap hn 4 2 (by omega) (by omega)
  have h27 := small_row_gap hn 2 5 (by omega) (by omega)
  unfold drop at *
  simp only [Nat.reduceAdd,gapFloor] at *
  omega

theorem gamma_row_cut (n y c : ℕ) :
    gamma (n/3^y) c =
      if drop n y=2 then if c=(rowLength n y-1)%3 then 1 else 0
      else if drop n y=1 ∧ drop n (y+1)=2 ∧ drop n (y+2)=2 then
        if c=rowLength n y%3 then 1 else 0
      else 0 := by
  have hd0 := drop_cut n 0 y 0 (by omega)
  have hd1 := drop_cut n 0 y 1 (by omega)
  have hd2 := drop_cut n 0 y 2 (by omega)
  have hl := rowLength_cut n 0 y 0
  simp only [Nat.pow_zero,Nat.one_mul,Nat.zero_add,Nat.sub_zero] at hd0 hd1 hd2 hl
  simp only [gamma,hd0,hd1,hd2,hl,Nat.add_comm]

#print axioms head122_tail
#print axioms head212_tail
end Erdos168G1
end

-- ===== G1.BudgetTables =====
section
/-! Universal arithmetic in paper §§4–5. Parameters are arbitrary natural
numbers, not bounded test cases. Geometry supplying these budgets is separate. -/
namespace Erdos168G1.Budgets

def max3 (a b c : ℤ) : ℤ := max a (max b c)

def VB (k l mid r D1 D2 : ℤ) : Prop :=
  r ≤ l ∧ l ≤ D1-1 ∧ k-D2+1 ≤ r ∧ l+mid+r = k

def HB (n X Y Z E1 E2 : ℤ) : Prop :=
  X ≤ E1-1 ∧ X+Y ≤ E2-1 ∧ n+2-E2 ≤ Z ∧ X+Y+Z=n+1

end Erdos168G1.Budgets
end

-- ===== G1.FirstFailure =====
section
namespace Erdos168G1

/-- Exact same-cover extraction. The strip bound and candidate increment
are explicit inputs; neither is hidden inside the induction hypothesis. -/
theorem first_failure_split {n x y k : ℕ} {Y : Finset Point}
    (hY : IsCover (board n) Y) (hfail : Y.card < g n)
    (hg : G1At (n/(2^x*3^y)))
    (hstrip : k ≤ (Y.filter (fun p => ¬(x≤p.1 ∧ y≤p.2))).card)
    (hinc : g n ≤ g (n/(2^x*3^y))+k+1) :
    Y.card+1=g n ∧
      (restrictedCover n Y x y).card=g (n/(2^x*3^y)) ∧
      (Y.filter (fun p => ¬(x≤p.1 ∧ y≤p.2))).card=k ∧
      g n=g (n/(2^x*3^y))+k+1 := by
  have hr := hg.2 _ (restricted_isCover hY x y)
  have hs := cover_split hY x y
  omega

theorem no_failure_of_exact_strip {n x y k : ℕ} {Y : Finset Point}
    (hY : IsCover (board n) Y)
    (hg : G1At (n/(2^x*3^y)))
    (hstrip : k ≤ (Y.filter (fun p => ¬(x≤p.1 ∧ y≤p.2))).card)
    (hinc : g n ≤ g (n/(2^x*3^y))+k) : g n ≤ Y.card := by
  have hr := hg.2 _ (restricted_isCover hY x y)
  have hs := cover_split hY x y
  omega

namespace Budgets
end Budgets
#print axioms first_failure_split
end Erdos168G1
end

-- ===== G1.Thresholds =====
section
namespace Erdos168G1

theorem g_congr {n k : ℕ} (h : board n = board k) : g n = g k := by
  simp only [g,candidate,gamma,drop,rowLength,h]
  rfl

theorem g1_congr {n k : ℕ} (h : board n = board k) : G1At n ↔ G1At k := by
  simp only [G1At,h,g_congr h]

theorem board_between {lo hi n : ℕ} (hl : lo ≤ n) (hh : n ≤ hi)
    (heq : board lo = board hi) : board n = board lo := by
  apply Finset.Subset.antisymm
  · rw [heq]
    exact board_mono hh
  · exact board_mono hl

def LastCutoff (a : ℕ) : List ℕ → ℕ
  | [] => a
  | b::bs => LastCutoff b bs

def FlatGaps : List ℕ → Prop
  | [] => True
  | [_] => True
  | a::b::bs => board a = board (b-1) ∧ FlatGaps (b::bs)

/-- Converts seed thresholds PLUS checked constant-board gaps into the whole integer interval. -/
theorem fill_threshold_gaps (a : ℕ) (xs : List ℕ)
    (hseed : ∀ k ∈ a::xs, G1At k) (hgap : FlatGaps (a::xs))
    (n : ℕ) (hl : a ≤ n) (hh : n ≤ LastCutoff a xs) : G1At n := by
  induction xs generalizing a with
  | nil =>
    have : n=a := by simp only [LastCutoff] at hh; omega
    subst n
    exact hseed a (by simp)
  | cons b bs ih =>
    by_cases hn : n < b
    · have heq := board_between hl (show n ≤ b-1 by omega) hgap.1
      exact (g1_congr heq).mpr (hseed a (by simp))
    · apply ih b
      · intro k hk
        exact hseed k (List.mem_cons_of_mem _ hk)
      · exact hgap.2
      · omega
      · exact hh

/-- Strong induction interface, keeping the large-cutoff obligation explicit. -/
theorem g1_from_base_and_step
    (base : ∀ n, 256 ≤ n → n ≤ 55296 → G1At n)
    (step : ∀ n, 55296 < n →
      (∀ k, 256 ≤ k → k < n → G1At k) → G1At n) :
    ∀ n, 256 ≤ n → G1At n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hb : n ≤ 55296
    · exact base n hn hb
    · exact step n (by omega) (fun k hk hkn => ih k hkn hk)

#print axioms fill_threshold_gaps
end Erdos168G1
end

-- ===== G1.RealCutoff =====
section
namespace Erdos168G1

noncomputable section

/-- The real-cutoff board. Membership below is proved to be exactly
2^a 3^b ≤ t, rather than an approximation to that set. -/
def realBoard (t : ℝ) : Finset Point := board ⌊t⌋₊

theorem mem_realBoard {t : ℝ} (ht : 0≤t) (p : Point) :
    p ∈ realBoard t ↔ (2:ℝ)^p.1*3^p.2≤t := by
  rw [realBoard,mem_board,Nat.le_floor_iff ht]
  simp [weight]

def realGamma (t : ℝ) (c : ℕ) : ℕ := gamma ⌊t⌋₊ c
def realCandidate (t : ℝ) (c : ℕ) : ℕ := (colourPoints (realBoard t) c).card-realGamma t c
def realG (t : ℝ) : ℕ := min (realCandidate t 0) (min (realCandidate t 1) (realCandidate t 2))

def G1Real (t : ℝ) : Prop :=
  (∃ Y, IsCover (realBoard t) Y ∧ Y.card=realG t) ∧
  ∀ Y, IsCover (realBoard t) Y → realG t≤Y.card

theorem real_iff_integer (t : ℝ) : G1Real t ↔ G1At ⌊t⌋₊ := Iff.rfl

/-- This is a transfer interface, NOT a proof of the missing universal integer step. -/
theorem real_from_integer
    (hall : ∀ n, 256≤n → G1At n) : ∀ t : ℝ, 256≤t → G1Real t := by
  intro t ht
  apply (real_iff_integer t).mpr
  apply hall
  apply (Nat.le_floor_iff (by linarith : 0≤t)).mpr
  exact_mod_cast ht

#print axioms mem_realBoard
end
end Erdos168G1
end
