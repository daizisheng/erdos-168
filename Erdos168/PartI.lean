import Mathlib

/-!
# Erdős Problem 168: common definitions

`NonTernary`, `IntervalNonTernarySets` and `F` are copied verbatim from
formal-conjectures (FormalConjectures/ErdosProblems/168.lean).
`Point`, `weight`, `board`, `IsCover` are the 3-smooth "Ferrers board"
of the Graham–Spencer–Witsenhausen decomposition: the point (a,b) stands
for the integer 2^a 3^b, and a corner {(a,b),(a+1,b),(a,b+1)} stands for
a triple {x, 2x, 3x}.
-/

namespace Erdos168

/-- Say a finite set of natural numbers is *non ternary* if it contains no
3-term arithmetic progression of the form `n, 2n, 3n`. -/
def NonTernary (S : Finset ℕ) : Prop := ∀ n : ℕ, n ∉ S ∨ 2*n ∉ S ∨ 3*n ∉ S

/-- The (fin)set of non ternary subsets of `{1,...,N}`. -/
def IntervalNonTernarySets (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 N).powerset.filter
    fun S => ∀ n ∈ Finset.Icc 1 (N / 3 : ℕ), n ∉ S ∨ 2*n ∉ S ∨ 3*n ∉ S

/-- `F N` is the size of the largest non ternary subset of `{1,...,N}`. -/
abbrev F (N : ℕ) : ℕ := (IntervalNonTernarySets N).sup Finset.card

abbrev Point := ℕ × ℕ

/-- The point `(a,b)` stands for the integer `2^a * 3^b`. -/
def weight (p : Point) : ℕ := 2 ^ p.1 * 3 ^ p.2

/-- The board of cutoff `n`: all `(a,b)` with `2^a 3^b ≤ n`. -/
def board (n : ℕ) : Finset Point :=
  ((Finset.range (Nat.log 2 n + 1)).product
    (Finset.range (Nat.log 3 n + 1))).filter (fun p => weight p ≤ n)

/-- `Y` is a subset of `D` meeting every corner `{(a,b),(a+1,b),(a,b+1)}` contained in `D`. -/
def IsCover (D Y : Finset Point) : Prop :=
  Y ⊆ D ∧ ∀ a b, (a,b) ∈ D → (a+1,b) ∈ D → (a,b+1) ∈ D →
    (a,b) ∈ Y ∨ (a+1,b) ∈ Y ∨ (a,b+1) ∈ Y

/-- `tau n`: the minimum size of a cover of `board n`. -/
noncomputable def tau (n : ℕ) : ℕ := sInf {k | ∃ Y, IsCover (board n) Y ∧ Y.card = k}

/-- The Graham–Spencer–Witsenhausen constant written with jump indicators:
`1 - (1/3) * Σ_{v 3-smooth} (tau v - tau (v-1)) / v`. -/
noncomputable def rho : ℝ :=
  1 - (1/3 : ℝ) * ∑' p : Point, ((tau (weight p) : ℝ) - tau (weight p - 1)) / weight p

/-- Colour of a point, `(a + 2b) mod 3`, as in the G1 development. -/
def colour (p : Point) : ℕ := (p.1 + 2 * p.2) % 3

/-- Number of points of colour `i` on `board n`. -/
def colourCount (n i : ℕ) : ℕ := ((board n).filter (fun p => colour p = i)).card

/-- Row length and row drop, verbatim from the G1 development. -/
def rowLength (n b : ℕ) : ℕ := ((board n).filter (fun p => p.2 = b)).card
def drop (n b : ℕ) : ℕ := rowLength n b - rowLength n (b+1)

/-- The G1 correction, verbatim from the G1 development. -/
def gamma (n c : ℕ) : ℕ :=
  if drop n 0 = 2 then
    if c = (rowLength n 0 - 1) % 3 then 1 else 0
  else if drop n 0 = 1 ∧ drop n 1 = 2 ∧ drop n 2 = 2 then
    if c = rowLength n 0 % 3 then 1 else 0
  else 0

/-- Number of axis points `(0,b)` of `board n` with colour `i` (colour of `(0,b)` is `2b mod 3`). -/
def axisCount (n i : ℕ) : ℕ := ((Finset.range (Nat.log 3 n + 1)).filter (fun b => (2 * b) % 3 = i)).card

/-- The G1 value `g n = min_c (N_c - γ_c)` (natural subtraction, as in the G1 development). -/
def g1val (n : ℕ) : ℕ :=
  min (colourCount n 0 - gamma n 0) (min (colourCount n 1 - gamma n 1) (colourCount n 2 - gamma n 2))

/-- The jump points of τ below 256 (paper Lemma `lem:small`). -/
def smallJumps : List ℕ := [3, 9, 18, 27, 54, 81, 108, 192, 243]

end Erdos168




open scoped BigOperators

namespace Erdos168

theorem weight_pos (p : Point) : 0 < weight p := by
  unfold weight
  positivity

theorem weight_injective : Function.Injective weight := by
  intro p q h
  have h2 (r : Point) : (weight r).factorization 2 = r.1 := by
    rw [weight, Nat.factorization_mul (by positivity) (by positivity),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
    simp
  have h3 (r : Point) : (weight r).factorization 3 = r.2 := by
    rw [weight, Nat.factorization_mul (by positivity) (by positivity),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
    simp
  exact Prod.ext (by rw [← h2 p, ← h2 q, h]) (by rw [← h3 p, ← h3 q, h])

theorem mem_board_iff {p : Point} {t : ℕ} : p ∈ board t ↔ weight p ≤ t := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, h⟩
    · apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_log_of_pow_le (by decide : 1 < 2)
      exact (Nat.le_mul_of_pos_right _ (by positivity)).trans h
    · apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_log_of_pow_le (by decide : 1 < 3)
      exact (Nat.le_mul_of_pos_left _ (by positivity)).trans h

theorem tau_attained (t : ℕ) : ∃ Y, IsCover (board t) Y ∧ Y.card = tau t := by
  change tau t ∈ {k | ∃ Y, IsCover (board t) Y ∧ Y.card = k}
  unfold tau
  apply Nat.sInf_mem
  exact ⟨(board t).card, board t, ⟨fun _ h => h, fun _ _ h _ _ => Or.inl h⟩, rfl⟩

theorem tau_le_card_of_cover {t : ℕ} {Y : Finset Point} (h : IsCover (board t) Y) :
    tau t ≤ Y.card :=
  Nat.sInf_le ⟨Y, h, rfl⟩

theorem tau_mono : Monotone tau := by
  classical
  intro s t hst
  have hboard : board s ⊆ board t := fun _ hp => mem_board_iff.mpr ((mem_board_iff.mp hp).trans hst)
  obtain ⟨Y, hY, hcard⟩ := tau_attained t
  have hc : IsCover (board s) (Y ∩ board s) := by
    refine ⟨fun _ hp => (Finset.mem_inter.mp hp).2, ?_⟩
    intro a b ha hb hc
    rcases hY.2 a b (hboard ha) (hboard hb) (hboard hc) with hy | hy | hy
    · exact Or.inl (Finset.mem_inter.mpr ⟨hy, ha⟩)
    · exact Or.inr (Or.inl (Finset.mem_inter.mpr ⟨hy, hb⟩))
    · exact Or.inr (Or.inr (Finset.mem_inter.mpr ⟨hy, hc⟩))
  calc
    tau s ≤ (Y ∩ board s).card := tau_le_card_of_cover hc
    _ ≤ Y.card := Finset.card_le_card Finset.inter_subset_left
    _ = tau t := hcard

private theorem board_succ_insert {t : ℕ} {p : Point} (hp : weight p = t + 1) :
    board (t + 1) = insert p (board t) := by
  ext q
  simp only [mem_board_iff, Finset.mem_insert]
  refine ⟨fun h => ?_, ?_⟩
  · by_cases hqt : weight q ≤ t
    · exact Or.inr hqt
    · exact Or.inl (weight_injective (by omega))
  · rintro (rfl | h)
    · exact hp.le
    · omega

private theorem board_succ_eq {t : ℕ} (ht : ¬ ∃ p, weight p = t + 1) :
    board (t + 1) = board t := by
  ext p
  simp only [mem_board_iff]
  refine ⟨fun h => ?_, fun h => by omega⟩
  have hp : weight p ≠ t + 1 := fun h => ht ⟨p, h⟩
  omega

theorem tau_jump_le (t : ℕ) : tau t - tau (t - 1) ≤ 1 := by
  classical
  cases t with
  | zero => simp
  | succ t =>
    change tau (t + 1) - tau t ≤ 1
    by_cases h : ∃ p, weight p = t + 1
    · obtain ⟨p, hp⟩ := h
      obtain ⟨Y, hY, hcard⟩ := tau_attained t
      have hc : IsCover (board (t + 1)) (insert p Y) := by
        rw [board_succ_insert hp]
        refine ⟨Finset.insert_subset_insert p hY.1, ?_⟩
        intro a b ha hb hc
        simp only [Finset.mem_insert] at ha hb hc ⊢
        rcases ha with rfl | ha
        · exact Or.inl (Or.inl rfl)
        rcases hb with he | hb
        · exact Or.inr (Or.inl (Or.inl he))
        rcases hc with he | hc
        · exact Or.inr (Or.inr (Or.inl he))
        rcases hY.2 a b ha hb hc with h | h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr (Or.inr h))
      have hle := tau_le_card_of_cover hc
      have hcard' := Finset.card_insert_le p Y
      omega
    · simp [tau, board_succ_eq h]

theorem tau_eq_sum_board (t : ℕ) :
    tau t = ∑ p ∈ board t, (tau (weight p) - tau (weight p - 1)) := by
  classical
  induction t with
  | zero =>
    have he : board 0 = ∅ := by
      ext p
      simp only [mem_board_iff, Finset.notMem_empty, iff_false]
      exact not_le_of_gt (weight_pos p)
    have hle : tau 0 ≤ 0 := by
      apply tau_le_card_of_cover (Y := ∅)
      rw [he]
      simp [IsCover]
    rw [he, Finset.sum_empty]
    omega
  | succ t ih =>
    change tau (t + 1) = ∑ p ∈ board (t + 1), _
    by_cases h : ∃ p, weight p = t + 1
    · obtain ⟨p, hp⟩ := h
      have hp' : p ∉ board t := by simp [mem_board_iff, hp]
      rw [board_succ_insert hp, Finset.sum_insert hp', ← ih, hp]
      have hmono : tau t ≤ tau (t + 1) := tau_mono (by omega)
      simp only [Nat.add_sub_cancel]
      omega
    · rw [board_succ_eq h, ← ih, tau, board_succ_eq h]
      rfl

end Erdos168


open Filter

namespace Erdos168

def coprimeCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun r => Nat.Coprime r 6)).card

theorem coprimeCount_le (n : ℕ) : coprimeCount n ≤ n := by
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem coprimeCount_mono : Monotone coprimeCount := by
  intro m n hmn
  apply Finset.card_le_card
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
  exact ⟨⟨hr.1.1, hr.1.2.trans hmn⟩, hr.2⟩

private theorem coprimeCount_six_mul (k : ℕ) : coprimeCount (6 * k) = 2 * k := by
  have interval (n : ℕ) : coprimeCount n =
      ((Finset.Ico 1 (1 + n)).filter (fun r => Nat.Coprime 6 r)).card := by
    unfold coprimeCount
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    rw [Nat.coprime_comm (m := r) (n := 6)]
    omega
  induction k with
  | zero => simp [coprimeCount]
  | succ k ih =>
    rw [interval] at ih ⊢
    have split : Finset.Ico 1 (1 + 6 * (k + 1)) =
        Finset.Ico 1 (1 + 6 * k) ∪ Finset.Ico (1 + 6 * k) (1 + 6 * k + 6) := by
      rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega), Nat.mul_succ, add_assoc]
    rw [split, Finset.filter_union, Finset.card_union_of_disjoint,
      Nat.filter_coprime_Ico_eq_totient, ih]
    · have h : Nat.totient 6 = 2 := by decide
      rw [h]
      omega
    · exact (Finset.Ico_disjoint_Ico_consecutive _ _ _).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private theorem tendsto_nat_quotient_ratio (d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) / (N : ℝ)) atTop
      (nhds (1 / (d : ℝ))) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := (tendsto_mod_div_atTop_nhds_zero_nat hd).const_sub (1 : ℝ)
  have h' := h.div_const (d : ℝ)
  simp only [sub_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hq : ((N % d : ℕ) : ℝ) + (d : ℝ) * ((N / d : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.mod_add_div N d
  field_simp
  linarith

theorem tendsto_coprimeCount_div (v : ℕ) (hv : 0 < v) :
    Tendsto (fun N : ℕ => (coprimeCount (N / v) : ℝ) / (N : ℝ)) atTop
      (nhds (1 / (3 * (v : ℝ)))) := by
  have hL : Tendsto (fun N : ℕ => 2 * (((N / (v * 6) : ℕ) : ℝ) / (N : ℝ))) atTop
       (nhds (1 / (3 * (v : ℝ)))) := by
    have h := (tendsto_nat_quotient_ratio (v * 6) (by omega)).const_mul (2 : ℝ)
    convert h using 2
    push_cast
    have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp
    ring
  have hU := hL.add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  rw [add_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU ?_ ?_
  · intro N
    have hn : 6 * (N / v / 6) ≤ N / v := by omega
    have hc := coprimeCount_mono hn
    rw [coprimeCount_six_mul, Nat.div_div_eq_div_mul] at hc
    have hcR : 2 * ((N / (v * 6) : ℕ) : ℝ) ≤ (coprimeCount (N / v) : ℝ) := by
      exact_mod_cast hc
    change 2 * (_ / _) ≤ _
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcR (by positivity)
  · intro N
    have hn : N / v ≤ 6 * (N / v / 6 + 1) := by omega
    have hc := coprimeCount_mono hn
    rw [coprimeCount_six_mul, Nat.div_div_eq_div_mul] at hc
    have hcR : (coprimeCount (N / v) : ℝ) ≤ 2 * (((N / (v * 6) : ℕ) : ℝ) + 1) := by
      exact_mod_cast hc
    calc
      _ ≤ (2 * (((N / (v * 6) : ℕ) : ℝ) + 1)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hcR (by positivity)
      _ = _ := by rw [mul_add, add_div, mul_one, mul_div_assoc]

end Erdos168


namespace Erdos168

open Filter Topology

private theorem summable_weight_reciprocal :
    Summable (fun p : Point => 1 / (weight p : ℝ)) := by
  have h₂ : Summable (fun a : ℕ => (1 / 2 : ℝ) ^ a) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h₃ : Summable (fun b : ℕ => (1 / 3 : ℝ) ^ b) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (h₂.mul_of_nonneg h₃ (fun a => by positivity) (fun b => by positivity)).congr ?_
  intro p
  simp [weight, Nat.cast_mul, Nat.cast_pow, one_div, mul_comm]

theorem tendsto_gsw_jump_series
    (count : ℕ → ℕ)
    (hcount_le : ∀ n, count n ≤ n)
    (hcount : ∀ v : ℕ, 0 < v →
      Tendsto (fun N : ℕ => (count (N / v) : ℝ) / (N : ℝ)) atTop
        (𝓝 (1 / (3 * (v : ℝ)))))
    (hweight : ∀ p, 0 < weight p)
    (hjump : ∀ t, tau t - tau (t - 1) ≤ 1)
    (hmono : Monotone tau) :
    Tendsto (fun N : ℕ => ∑' p : Point,
        ((tau (weight p) : ℝ) - tau (weight p - 1)) *
          ((count (N / weight p) : ℝ) / (N : ℝ))) atTop
      (𝓝 ((1 / 3 : ℝ) * ∑' p : Point,
        ((tau (weight p) : ℝ) - tau (weight p - 1)) / weight p)) := by
  let jump (p : Point) : ℝ := (tau (weight p) : ℝ) - tau (weight p - 1)
  have hjump_nonneg (p : Point) : 0 ≤ jump p := by
    exact sub_nonneg.mpr (by exact_mod_cast hmono (Nat.sub_le (weight p) 1))
  have hjump_le (p : Point) : jump p ≤ 1 := by
    dsimp [jump]
    rw [← Nat.cast_sub (hmono (Nat.sub_le (weight p) 1))]
    exact_mod_cast hjump (weight p)
  have hpointwise (p : Point) :
      Tendsto (fun N : ℕ => jump p * ((count (N / weight p) : ℝ) / (N : ℝ))) atTop
        (𝓝 ((1 / 3 : ℝ) * (jump p / weight p))) := by
    convert (hcount (weight p) (hweight p)).const_mul (jump p) using 1
    congr 1
    ring
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ p : Point,
      ‖jump p * ((count (N / weight p) : ℝ) / (N : ℝ))‖ ≤ 1 / (weight p : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN p
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hvpos : (0 : ℝ) < weight p := by exact_mod_cast hweight p
    have hc : (count (N / weight p) : ℝ) * weight p ≤ N := by
      exact_mod_cast
        (Nat.mul_le_mul_right (weight p) (hcount_le (N / weight p))).trans
          (Nat.div_mul_le_self N (weight p))
    have hquot_nonneg : 0 ≤ (count (N / weight p) : ℝ) / (N : ℝ) := by positivity
    have hquot : (count (N / weight p) : ℝ) / (N : ℝ) ≤ 1 / (weight p : ℝ) := by
      apply (div_le_div_iff₀ hNpos hvpos).2
      simpa using hc
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hjump_nonneg p) hquot_nonneg)]
    calc
      jump p * ((count (N / weight p) : ℝ) / N) ≤
          1 * ((count (N / weight p) : ℝ) / N) :=
        mul_le_mul_of_nonneg_right (hjump_le p) hquot_nonneg
      _ ≤ 1 / (weight p : ℝ) := by simpa using hquot
  simpa only [tsum_mul_left, jump] using
    tendsto_tsum_of_dominated_convergence summable_weight_reciprocal hpointwise hdom

end Erdos168


namespace Erdos168

open scoped BigOperators

private def roots (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun r => Nat.Coprime r 6

private def atValue (u : Σ _ : ℕ, Point) : ℕ := u.1 * weight u.2

private theorem core_exists (n : ℕ) (hn : 0 < n) :
    ∃ r : ℕ, ∃ p : Point, Nat.Coprime r 6 ∧ 0 < r ∧ r * weight p = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : 2 ∣ n
    · have nh : 0 < n / 2 := by omega
      obtain ⟨r, ⟨a,b⟩, hc, hr, he⟩ := ih (n / 2) (by omega) nh
      refine ⟨r, (a + 1,b), hc, hr, ?_⟩
      have hm : n / 2 * 2 = n := Nat.div_mul_cancel h2
      simpa [weight, pow_succ, mul_assoc, mul_left_comm, mul_comm] using
        (congrArg (fun k : ℕ => k * 2) he).trans hm
    by_cases h3 : 3 ∣ n
    · have nh : 0 < n / 3 := by omega
      obtain ⟨r, ⟨a,b⟩, hc, hr, he⟩ := ih (n / 3) (by omega) nh
      refine ⟨r, (a,b + 1), hc, hr, ?_⟩
      have hm : n / 3 * 3 = n := Nat.div_mul_cancel h3
      simpa [weight, pow_succ, mul_assoc, mul_left_comm, mul_comm] using
        (congrArg (fun k : ℕ => k * 3) he).trans hm
    refine ⟨n, (0,0), ?_, hn, by simp [weight]⟩
    have hd2 := (Nat.prime_two.coprime_iff_not_dvd).2 h2
    have hd3 := (Nat.prime_three.coprime_iff_not_dvd).2 h3
    exact (show Nat.Coprime (2 * 3) n from (Nat.coprime_mul_iff_left).2 ⟨hd2, hd3⟩).symm

private theorem core_unique (x y : Σ _ : ℕ, Point)
    (hx : 0 < x.1) (hy : 0 < y.1) (cx : Nat.Coprime x.1 6) (cy : Nat.Coprime y.1 6)
    (h : atValue x = atValue y) : x = y := by
  have aux (r : ℕ) (hr : 0 < r) (hc : Nat.Coprime r 6) (p : Point) :
      (r * weight p).factorization 2 = p.1 ∧ (r * weight p).factorization 3 = p.2 := by
    have hr2 : ¬ 2 ∣ r := Nat.prime_two.coprime_iff_not_dvd.mp
      (hc.symm.of_dvd_left (by decide : 2 ∣ 6))
    have hr3 : ¬ 3 ∣ r := Nat.prime_three.coprime_iff_not_dvd.mp
      (hc.symm.of_dvd_left (by decide : 3 ∣ 6))
    rw [Nat.factorization_mul hr.ne' (weight_pos p).ne']
    simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hr2,
      Nat.factorization_eq_zero_of_not_dvd hr3, zero_add]
    unfold weight
    rw [Nat.factorization_mul (by positivity) (by positivity)]
    simp [Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
  have ex := aux x.1 hx cx x.2
  have ey := aux y.1 hy cy y.2
  have ep : x.2 = y.2 := Prod.ext (ex.1.symm.trans ((congrArg (fun v : ℕ => v.factorization 2) h).trans ey.1))
    (ex.2.symm.trans ((congrArg (fun v : ℕ => v.factorization 3) h).trans ey.2))
  have er : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right (weight_pos x.2) (by simpa [atValue, ← ep] using h)
  cases x
  cases y
  simp_all

private theorem mem_roots {N r : ℕ} : r ∈ roots N ↔ 1 ≤ r ∧ r ≤ N ∧ Nat.Coprime r 6 := by
  simp [roots, and_assoc]

private theorem img_card (N : ℕ) (Y : ℕ → Finset Point) :
    ((roots N).sigma Y |>.image atValue).card = ∑ r ∈ roots N, (Y r).card := by
  classical
  rw [Finset.card_image_of_injOn, Finset.card_sigma]
  intro x hx y hy he
  obtain ⟨hx, _⟩ := Finset.mem_sigma.mp hx
  obtain ⟨hy, _⟩ := Finset.mem_sigma.mp hy
  obtain ⟨hr, _, hc⟩ := mem_roots.mp hx
  obtain ⟨hs, _, hd⟩ := mem_roots.mp hy
  exact core_unique x y hr hs hc hd he

private theorem full_cover_iff (N : ℕ) (C : Finset ℕ) :
    (Finset.Icc 1 N \ C) ∈ IntervalNonTernarySets N ↔
      ∀ n ∈ Finset.Icc 1 (N / 3), n ∈ C ∨ 2*n ∈ C ∨ 3*n ∈ C := by
  classical
  simp only [IntervalNonTernarySets, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun h n hn => ?_, fun h => ⟨Finset.sdiff_subset, fun n hn => ?_⟩⟩
  · have hn' := Finset.mem_Icc.mp hn
    have h1 : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h2 : 2*n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h3 : 3*n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simpa [Finset.mem_sdiff, h1, h2, h3] using h.2 n hn
  · rcases h n hn with h | h | h
    · exact Or.inl fun hn => (Finset.mem_sdiff.mp hn).2 h
    · exact Or.inr (Or.inl fun hn => (Finset.mem_sdiff.mp hn).2 h)
    · exact Or.inr (Or.inr fun hn => (Finset.mem_sdiff.mp hn).2 h)

private theorem mem_Icc_atValue {N r : ℕ} {p : Point}
    (hr : 0 < r) (hp : p ∈ board (N / r)) :
    atValue ⟨r,p⟩ ∈ Finset.Icc 1 N := by
  apply Finset.mem_Icc.mpr
  constructor
  · exact Nat.mul_pos hr (weight_pos p)
  · simpa [atValue, Nat.mul_comm] using (Nat.le_div_iff_mul_le hr).mp (mem_board_iff.mp hp)

private theorem corner_values (r a b : ℕ) :
    atValue ⟨r, (a+1,b)⟩ = 2 * atValue ⟨r,(a,b)⟩ ∧
    atValue ⟨r, (a,b+1)⟩ = 3 * atValue ⟨r,(a,b)⟩ := by
  simp [atValue, weight, pow_succ, mul_assoc, mul_left_comm, mul_comm]

private theorem minimum_tau {n : ℕ} {Y : Finset Point} (hY : IsCover (board n) Y) :
    tau n ≤ Y.card := by
  unfold tau
  exact Nat.sInf_le ⟨Y, hY, rfl⟩

private theorem bound_covers_lower (N : ℕ) (C : Finset ℕ) (hC : C ⊆ Finset.Icc 1 N)
    (hit : ∀ n ∈ Finset.Icc 1 (N / 3), n ∈ C ∨ 2*n ∈ C ∨ 3*n ∈ C) :
    (∑ r ∈ roots N, tau (N / r)) ≤ C.card := by
  classical
  let Y (r : ℕ) := (board (N / r)).filter (fun p => atValue ⟨r,p⟩ ∈ C)
  have hY (r : ℕ) (hr : r ∈ roots N) : IsCover (board (N / r)) (Y r) := by
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro a b h1 h2 h3
    have r0 := (mem_roots.mp hr).1
    have hn := Finset.mem_Icc.mp (mem_Icc_atValue r0 h1)
    have hn3 := Finset.mem_Icc.mp (mem_Icc_atValue r0 h3)
    have hv := corner_values r a b
    rw [hv.2] at hn3
    have hhit := hit _ (Finset.mem_Icc.mpr ⟨hn.1, by omega⟩)
    simpa [Y, h1, h2, h3, hv.1, hv.2] using hhit
  have im : ((roots N).sigma Y).image atValue = C := by
    ext n
    constructor
    · rintro hn
      obtain ⟨⟨r,p⟩, hp, rfl⟩ := Finset.mem_image.mp hn
      exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    · intro hn
      have hn' := Finset.mem_Icc.mp (hC hn)
      obtain ⟨r,p,hc,hr,he⟩ := core_exists n hn'.1
      have hpr : r ≤ n := by
        rw [← he]
        simpa using Nat.mul_le_mul_left r (weight_pos p)
      have hp : p ∈ board (N / r) := by
        apply mem_board_iff.mpr
        exact (Nat.le_div_iff_mul_le hr).mpr (by simpa [Nat.mul_comm, he] using hn'.2)
      exact Finset.mem_image.mpr ⟨⟨r,p⟩, Finset.mem_sigma.mpr
        ⟨mem_roots.mpr ⟨hr, hpr.trans hn'.2, hc⟩, Finset.mem_filter.mpr
          ⟨hp, by simpa [atValue, he] using hn⟩⟩, he⟩
  rw [← im, img_card]
  exact Finset.sum_le_sum fun r hr => minimum_tau (hY r hr)

private theorem bound_covers_upper (N : ℕ) :
    ∃ C : Finset ℕ, C ⊆ Finset.Icc 1 N ∧
      (∀ n ∈ Finset.Icc 1 (N / 3), n ∈ C ∨ 2*n ∈ C ∨ 3*n ∈ C) ∧
      C.card = ∑ r ∈ roots N, tau (N / r) := by
  classical
  choose Y hY hycard using fun r : ℕ => tau_attained (N / r)
  let C := ((roots N).sigma Y).image atValue
  have cover_mem (r : ℕ) (p : Point) (hr : r ∈ roots N) (hp : p ∈ Y r) :
      atValue ⟨r,p⟩ ∈ C :=
    Finset.mem_image.mpr ⟨⟨r,p⟩, Finset.mem_sigma.mpr ⟨hr,hp⟩, rfl⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · rintro n hn
    obtain ⟨⟨r,p⟩, hp, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hr, hp⟩ := Finset.mem_sigma.mp hp
    exact mem_Icc_atValue (mem_roots.mp hr).1 ((hY r).1 hp)
  · intro n hn
    obtain ⟨hn0, hnl⟩ := Finset.mem_Icc.mp hn
    obtain ⟨r,⟨a,b⟩,hc,hr,he⟩ := core_exists n hn0
    have he' : atValue ⟨r,(a,b)⟩ = n := he
    obtain ⟨h2,h3⟩ := corner_values r a b
    have hboard (p : Point) (h : atValue ⟨r,p⟩ ≤ N) : p ∈ board (N / r) :=
      mem_board_iff.mpr <| (Nat.le_div_iff_mul_le hr).mpr (by simpa [atValue, Nat.mul_comm] using h)
    have hp := hboard (a,b) (by omega)
    have hp2 := hboard (a+1,b) (by omega)
    have hp3 := hboard (a,b+1) (by omega)
    have hpr : r ≤ n := by
      rw [← he]
      simpa using Nat.mul_le_mul_left r (weight_pos (a,b))
    have hr' : r ∈ roots N := mem_roots.mpr ⟨hr, by omega, hc⟩
    rcases (hY r).2 a b hp hp2 hp3 with hp | hp | hp
    · exact Or.inl (by simpa [he'] using cover_mem r (a,b) hr' hp)
    · exact Or.inr (Or.inl (by simpa [he', h2] using cover_mem r (a+1,b) hr' hp))
    · exact Or.inr (Or.inr (by simpa [he', h3] using cover_mem r (a,b+1) hr' hp))
  · exact (img_card N Y).trans (Finset.sum_congr rfl fun r _ => hycard r)

theorem task92_component_formula (N : ℕ) :
    N - F N = ∑ r ∈ (Finset.Icc 1 N).filter (fun r => Nat.Coprime r 6), tau (N / r) := by
  classical
  let I := Finset.Icc 1 N
  have hI : I.card = N := by simp [I]
  let L := ∑ r ∈ roots N, tau (N / r)
  change N - F N = L
  have hs (S : Finset ℕ) (hS : S ∈ IntervalNonTernarySets N) : S ⊆ I :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  obtain ⟨C, hC, hhit, hcard⟩ := bound_covers_upper N
  have hle : L ≤ N := by
    rw [show L = C.card from hcard.symm]
    simpa [hI] using Finset.card_le_card hC
  suffices hF : F N = N - L by omega
  refine le_antisymm (Finset.sup_le ?_) ?_
  · intro S hS
    let D := I \ S
    have hD : D ⊆ I := Finset.sdiff_subset
    have hSD : I \ D = S := by
      ext n
      have hns : n ∈ S → n ∈ I := fun h => hs S hS h
      simp only [D, Finset.mem_sdiff]
      tauto
    have hHd := (full_cover_iff N D).mp (by simpa [← hSD] using hS)
    have hlow : L ≤ D.card := bound_covers_lower N D hD hHd
    rw [Finset.card_sdiff_of_subset (hs S hS), hI] at hlow
    have hsl : S.card ≤ N := by simpa [hI] using Finset.card_le_card (hs S hS)
    omega
  · have hS := Finset.le_sup (f := Finset.card) ((full_cover_iff N C).mpr hhit)
    rw [Finset.card_sdiff_of_subset hC, hI, hcard] at hS
    exact hS

end Erdos168


namespace Erdos168

open scoped BigOperators
open Filter

private def componentRoots (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun r => Nat.Coprime r 6

private noncomputable def jump (p : Point) : ℕ := tau (weight p) - tau (weight p - 1)

private theorem sum_components_as_jumps (N : ℕ) :
    (∑ r ∈ componentRoots N, tau (N / r)) =
      ∑ p ∈ board N, jump p * coprimeCount (N / weight p) := by
  classical
  have hboard (r : ℕ) :
      board (N / r) = (board N).filter (fun p => weight p ≤ N / r) := by
    ext p
    simp only [Finset.mem_filter, mem_board_iff]
    exact ⟨fun h => ⟨h.trans (Nat.div_le_self N r), h⟩, And.right⟩
  have hroots (p : Point) :
      componentRoots (N / weight p) =
        (componentRoots N).filter (fun r => weight p ≤ N / r) := by
    ext r
    simp only [componentRoots, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hr, hm⟩, hc⟩
      have hr' : 0 < r := hr
      have hm' := (Nat.le_div_iff_mul_le (weight_pos p)).mp hm
      exact ⟨⟨⟨hr, hm.trans (Nat.div_le_self _ _)⟩, hc⟩,
        (Nat.le_div_iff_mul_le hr').mpr (by simpa [Nat.mul_comm] using hm')⟩
    · rintro ⟨⟨⟨hr, _⟩, hc⟩, hm⟩
      have hr' : 0 < r := hr
      have hm' := (Nat.le_div_iff_mul_le hr').mp hm
      exact ⟨⟨hr, (Nat.le_div_iff_mul_le (weight_pos p)).mpr
        (by simpa [Nat.mul_comm] using hm')⟩, hc⟩
  calc
    (∑ r ∈ componentRoots N, tau (N / r)) =
        ∑ r ∈ componentRoots N, ∑ p ∈ board N, if weight p ≤ N / r then jump p else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [tau_eq_sum_board, hboard, Finset.sum_filter]
      rfl
    _ = ∑ p ∈ board N, ∑ r ∈ componentRoots N, if weight p ≤ N / r then jump p else 0 :=
      Finset.sum_comm
    _ = ∑ p ∈ board N, jump p * coprimeCount (N / weight p) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter, ← hroots, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl

private theorem normalized_component_sum (N : ℕ) :
    ((∑ r ∈ componentRoots N, tau (N / r) : ℕ) : ℝ) / (N : ℝ) =
      ∑' p : Point, ((tau (weight p) : ℝ) - tau (weight p - 1)) *
        ((coprimeCount (N / weight p) : ℝ) / (N : ℝ)) := by
  rw [sum_components_as_jumps N, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  rw [tsum_eq_sum (s := board N)]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.cast_mul, jump, Nat.cast_sub (tau_mono (Nat.sub_le _ _)), div_eq_mul_inv, mul_assoc]
  · intro p hp
    have h : N < weight p := lt_of_not_ge (fun h => hp (mem_board_iff.mpr h))
    rw [Nat.div_eq_of_lt h]
    simp [coprimeCount]

/-- The Graham–Spencer–Witsenhausen limit, in jump form. -/
theorem tendsto_F_div_rho :
    Filter.Tendsto (fun N : ℕ => (F N / N : ℝ)) Filter.atTop (nhds rho) := by
  have h := tendsto_gsw_jump_series coprimeCount coprimeCount_le
    tendsto_coprimeCount_div weight_pos tau_jump_le tau_mono
  have hseries : Tendsto (fun N : ℕ =>
      ((∑ r ∈ componentRoots N, tau (N / r) : ℕ) : ℝ) / (N : ℝ)) atTop
      (nhds ((1/3 : ℝ) * ∑' p : Point,
        ((tau (weight p) : ℝ) - tau (weight p - 1)) / weight p)) := by
    simpa only [normalized_component_sum] using h
  unfold rho
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hseries).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hmax : F N ≤ N := Finset.sup_le fun S hS => by
    have hsub : S ⊆ Finset.Icc 1 N :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    simpa using Finset.card_le_card hsub
  rw [← show N - F N = ∑ r ∈ componentRoots N, tau (N / r) from task92_component_formula N]
  rw [Nat.cast_sub hmax, sub_div, div_self (by exact_mod_cast (show N ≠ 0 by omega))]
  ring

end Erdos168


open scoped BigOperators

namespace Erdos168

private def corner131 (p : Point) : Finset Point :=
  {p, (p.1+1,p.2), (p.1,p.2+1)}

private def packingLoad131 (P : Finset (Point × ℕ)) (q : Point) : ℕ :=
  ∑ c ∈ P, if q ∈ corner131 c.1 then c.2 else 0

private theorem coverHits131 {D Y : Finset Point} (hY : IsCover D Y)
    {c : Point} (hc : corner131 c ⊆ D) :
    ∃ q ∈ Y, q ∈ corner131 c := by
  have h0 : c ∈ corner131 c := by simp [corner131]
  have h1 : (c.1+1,c.2) ∈ corner131 c := by simp [corner131]
  have h2 : (c.1,c.2+1) ∈ corner131 c := by simp [corner131]
  rcases hY.2 c.1 c.2 (hc (by simpa using h0)) (hc h1) (hc h2) with h|h|h
  · exact ⟨c,by simpa using h,h0⟩
  · exact ⟨_,h,h1⟩
  · exact ⟨_,h,h2⟩

/-- Integer-weighted corner packing bounds every cover from below. -/
private theorem packing_bound131 {D Y : Finset Point}
    (hY : IsCover D Y) (P : Finset (Point × ℕ)) (cap : ℕ)
    (hContain : ∀ c ∈ P, corner131 c.1 ⊆ D)
    (hCap : ∀ q ∈ D, packingLoad131 P q ≤ cap) :
    (∑ c ∈ P, c.2) ≤ cap * Y.card := by
  calc
    (∑ c ∈ P, c.2)
        ≤ ∑ c ∈ P, ∑ q ∈ Y, if q ∈ corner131 c.1 then c.2 else 0 := by
          apply Finset.sum_le_sum
          intro c hc
          obtain ⟨q,hq,hcorner⟩ := coverHits131 hY (hContain c hc)
          have hh := Finset.single_le_sum (f := fun q => if q ∈ corner131 c.1 then c.2 else 0)
            (fun q _ => Nat.zero_le _) hq
          simpa only [if_pos hcorner] using hh
    _ = ∑ q ∈ Y, packingLoad131 P q := by
          unfold packingLoad131
          rw [Finset.sum_comm]
    _ ≤ ∑ _q ∈ Y, cap :=
          Finset.sum_le_sum (fun q hq => hCap q (hY.1 hq))
    _ = cap * Y.card := by simp [Nat.mul_comm]

private theorem packing_tau_bound131 (n cap : ℕ)
    (P : Finset (Point × ℕ))
    (hContain : ∀ c ∈ P, corner131 c.1 ⊆ board n)
    (hCap : ∀ q ∈ board n, packingLoad131 P q ≤ cap) :
    (∑ c ∈ P, c.2) ≤ cap * tau n := by
  have ht : tau n ∈ {k | ∃ Y, IsCover (board n) Y ∧ Y.card = k} := by
    unfold tau
    apply Nat.sInf_mem
    exact ⟨(board n).card, board n, ⟨fun _ h => h, fun _ _ h _ _ => Or.inl h⟩, rfl⟩
  obtain ⟨Y,hY,hcard⟩ := ht
  rw [← hcard]
  exact packing_bound131 hY P cap hContain hCap

private theorem tau_lower_from_packing131 (n cap lower : ℕ)
    (P : Finset (Point × ℕ))
    (hContain : ∀ c ∈ P, corner131 c.1 ⊆ board n)
    (hCap : ∀ q ∈ board n, packingLoad131 P q ≤ cap)
    (hMass : cap * (lower - 1) < ∑ c ∈ P, c.2) : lower ≤ tau n := by
  by_contra! h
  have h' : tau n ≤ lower - 1 := by omega
  exact (not_lt_of_ge ((packing_tau_bound131 n cap P hContain hCap).trans
    (Nat.mul_le_mul_left cap h'))) hMass

/-- On a board of cutoff below `256` every point has `a < 8` and `b < 6`. -/
private theorem small_coords131 {a b n : ℕ} (h : weight (a,b) ≤ n) (hn : n < 256) :
    a < 8 ∧ b < 6 := by
  have h2 : 2^a ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h
  have h3 : 3^b ≤ n := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h
  constructor
  · by_contra hc
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 8 ≤ a by omega)
    norm_num at this
    omega
  · by_contra hc
    have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (show 6 ≤ b by omega)
    norm_num at this
    omega

/-- `tau_lower_from_packing131` with the board conditions stated through `weight`, so that a
numeric check never builds `board n`. -/
private theorem tau_lower_w131 (n cap lower : ℕ) (P : Finset (Point × ℕ)) (hn : n < 256)
    (hContain : ∀ c ∈ P, weight (c.1.1+1,c.1.2) ≤ n ∧ weight (c.1.1,c.1.2+1) ≤ n)
    (hCap : ∀ a < 8, ∀ b < 6, weight (a,b) ≤ n → packingLoad131 P (a,b) ≤ cap)
    (hMass : cap * (lower - 1) < ∑ c ∈ P, c.2) : lower ≤ tau n := by
  refine tau_lower_from_packing131 n cap lower P ?_ ?_ hMass
  · intro c hc q hq
    obtain ⟨h1,h2⟩ := hContain c hc
    rw [mem_board_iff]
    simp only [corner131, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    · refine le_trans ?_ h1
      unfold weight
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact h1
    · exact h2
  · intro q hq
    rw [mem_board_iff] at hq
    obtain ⟨ha,hb⟩ := small_coords131 hq hn
    exact hCap q.1 ha q.2 hb hq

theorem tau_ge_3_131 : 1 ≤ tau 3 :=
  tau_lower_w131 3 1 1 {((0,0),1)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tau_ge_9_131 : 2 ≤ tau 9 :=
  tau_lower_w131 9 2 2 {((0,0),1), ((0,1),1), ((1,0),1)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tau_ge_18_131 : 3 ≤ tau 18 :=
  tau_lower_w131 18 3 3
    {((0,0),2), ((0,1),1), ((1,0),1), ((1,1),1), ((2,0),2)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tau_ge_27_131 : 4 ≤ tau 27 :=
  tau_lower_w131 27 3 4
    {((0,0),2), ((0,1),1), ((0,2),2), ((1,0),1), ((1,1),1), ((2,0),2), ((3,0),1)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tau_ge_54_131 : 5 ≤ tau 54 :=
  tau_lower_w131 54 2 5
    {((0,0),1), ((0,1),1), ((0,2),1), ((1,0),1), ((1,2),1), ((2,0),1), ((2,1),1), ((4,0),2)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tau_ge_81_131 : 6 ≤ tau 81 :=
  tau_lower_w131 81 4 6
    {((0,0),2), ((0,1),2), ((0,2),2), ((0,3),2), ((1,0),2), ((1,2),2),
     ((2,0),2), ((2,1),2), ((3,0),1), ((3,1),1), ((4,0),3)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tau_ge_108_131 : 7 ≤ tau 108 :=
  tau_lower_w131 108 8 7
    {((0,0),5), ((0,1),3), ((0,2),3), ((0,3),5), ((1,0),3), ((1,1),2), ((1,2),3),
     ((2,0),5), ((2,1),1), ((2,2),4), ((3,0),3), ((3,1),4), ((4,0),4), ((5,0),4)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tau_ge_192_131 : 8 ≤ tau 192 :=
  tau_lower_w131 192 8 8
    {((0,0),5), ((0,1),3), ((0,2),5), ((0,3),3), ((1,0),3), ((1,1),2), ((1,2),1),
     ((1,3),4), ((2,0),3), ((2,1),3), ((2,2),4), ((3,0),5), ((4,1),8), ((6,0),8)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tau_ge_243_131 : 9 ≤ tau 243 :=
  tau_lower_w131 243 10 9
    {((0,0),6), ((0,1),4), ((0,2),6), ((0,3),4), ((0,4),6), ((1,0),4), ((1,1),2),
     ((1,2),2), ((1,3),4), ((2,0),5), ((2,1),3), ((2,2),5), ((3,0),5), ((3,2),5),
     ((4,0),5), ((4,1),5), ((5,0),5), ((6,0),5)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Erdos168


namespace Erdos168

private theorem isCoverChecked131 (n : ℕ) (Y : Finset Point)
    (hY : Y ⊆ board n) (hcheck : ∀ p ∈ board n,
      (p.1+1,p.2) ∈ board n → (p.1,p.2+1) ∈ board n →
      p ∈ Y ∨ (p.1+1,p.2) ∈ Y ∨ (p.1,p.2+1) ∈ Y) :
    IsCover (board n) Y := by
  refine ⟨hY,?_⟩
  intro a b ha hb hc
  exact hcheck (a,b) ha hb hc

private theorem tau_upper_checked131 (n bound : ℕ) (Y : Finset Point)
    (hY : Y ⊆ board n) (hcheck : ∀ p ∈ board n,
      (p.1+1,p.2) ∈ board n → (p.1,p.2+1) ∈ board n →
      p ∈ Y ∨ (p.1+1,p.2) ∈ Y ∨ (p.1,p.2+1) ∈ Y)
    (hsize : Y.card ≤ bound) : tau n ≤ bound :=
  (tau_le_card_of_cover (isCoverChecked131 n Y hY hcheck)).trans hsize


-- The cover checks below are decided as one proposition with nested binders.
set_option synthInstance.maxSize 2048

private theorem tau_upper_w131 (n bound : ℕ) (Y : Finset Point) (hn : n < 256)
    (hY : ∀ p ∈ Y, weight p ≤ n)
    (hcheck : ∀ a < 8, ∀ b < 6, weight (a+1,b) ≤ n ∧ weight (a,b+1) ≤ n →
      (a,b) ∈ Y ∨ (a+1,b) ∈ Y ∨ (a,b+1) ∈ Y)
    (hsize : Y.card ≤ bound) : tau n ≤ bound := by
  refine tau_upper_checked131 n bound Y (fun p hp => mem_board_iff.mpr (hY p hp)) ?_ hsize
  intro p _ h1 h2
  rw [mem_board_iff] at h1 h2
  obtain ⟨ha,-⟩ := small_coords131 h1 hn
  obtain ⟨-,hb⟩ := small_coords131 h2 hn
  exact hcheck p.1 (by omega) p.2 (by omega) ⟨h1,h2⟩

private theorem tau_le_2_131 : tau 2 ≤ 0 :=
  tau_upper_w131 2 0 ∅ (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem tau_le_8_131 : tau 8 ≤ 1 :=
  tau_upper_w131 8 1 {(1,0)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem tau_le_17_131 : tau 17 ≤ 2 :=
  tau_upper_w131 17 2 {(0,1), (2,0)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem tau_le_26_131 : tau 26 ≤ 3 :=
  tau_upper_w131 26 3 {(0,0), (1,1), (3,0)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem tau_le_53_131 : tau 53 ≤ 4 :=
  tau_upper_w131 53 4 {(0,2), (1,0), (2,1), (4,0)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem tau_le_80_131 : tau 80 ≤ 5 :=
  tau_upper_w131 80 5 {(0,1), (1,2), (2,0), (3,1), (4,0)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem tau_le_107_131 : tau 107 ≤ 6 :=
  tau_upper_w131 107 6 {(0,1), (0,3), (1,2), (2,0), (3,1), (5,0)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem tau_le_191_131 : tau 191 ≤ 7 :=
  tau_upper_w131 191 7 {(0,2), (1,0), (1,3), (2,1), (3,2), (4,0), (5,1)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem tau_le_242_131 : tau 242 ≤ 8 :=
  tau_upper_w131 242 8 {(0,2), (1,0), (1,3), (2,1), (3,0), (3,2), (4,1), (6,0)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem tau_le_255_131 : tau 255 ≤ 9 :=
  tau_upper_w131 255 9 {(0,2), (1,0), (1,3), (2,1), (3,0), (3,2), (4,1), (6,0), (0,4)} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


set_option maxRecDepth 8192 in
private theorem count_table131 (n : ℕ) (hn : n < 256) :
    (smallJumps.filter (· ≤ n)).length =
       (if n < 3 then 0 else if n < 9 then 1 else if n < 18 then 2 else
        if n < 27 then 3 else if n < 54 then 4 else if n < 81 then 5 else
        if n < 108 then 6 else if n < 192 then 7 else if n < 243 then 8 else 9) := by
  have small : ∀ n : Fin 256, (smallJumps.filter (· ≤ n.val)).length =
       (if n.val < 3 then 0 else if n.val < 9 then 1 else if n.val < 18 then 2 else
        if n.val < 27 then 3 else if n.val < 54 then 4 else if n.val < 81 then 5 else
        if n.val < 108 then 6 else if n.val < 192 then 7 else if n.val < 243 then 8 else 9) := by
    decide +kernel
  exact small ⟨n,hn⟩

/-- The `3`-smooth numbers below `256`, and `0`. -/
private def smooth131 : List ℕ :=
  [0,1,2,3,4,6,8,9,12,16,18,24,27,32,36,48,54,64,72,81,96,108,128,144,162,192,216,243]

/-- The largest element of `l` that is at most `n` (or `0`). -/
private def floorIn131 (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: l => if v ≤ n then max v (floorIn131 n l) else floorIn131 n l

private theorem floorIn_le131 (n : ℕ) (l : List ℕ) : floorIn131 n l ≤ n := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons v l ih =>
    unfold floorIn131
    split_ifs with h
    · exact max_le h ih
    · exact ih

private theorem le_floorIn131 (n : ℕ) (l : List ℕ) : ∀ v ∈ l, v ≤ n → v ≤ floorIn131 n l := by
  induction l with
  | nil => intro v hv; simp at hv
  | cons w l ih =>
    intro v hv hvn
    unfold floorIn131
    rcases List.mem_cons.mp hv with rfl|hv
    · rw [if_pos hvn]; exact le_max_left _ _
    · split_ifs
      · exact (ih v hv hvn).trans (le_max_right _ _)
      · exact ih v hv hvn

private theorem floorIn_mem131 (n : ℕ) (l : List ℕ) : floorIn131 n l = 0 ∨ floorIn131 n l ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons v l ih =>
    unfold floorIn131
    split_ifs
    · rcases max_choice v (floorIn131 n l) with h|h <;> rw [h]
      · exact Or.inr List.mem_cons_self
      · exact ih.imp_right (List.mem_cons_of_mem _)
    · exact ih.imp_right (List.mem_cons_of_mem _)

/-- `g1val n` depends on `n` only through `board n`. -/
private theorem g1val_congr131 {m n : ℕ} (h : board n = board m) : g1val n = g1val m := by
  unfold g1val colourCount gamma drop rowLength
  rw [h]

/-- Paper Lemma `lem:small`, for `g`: `g(n) = #{j ∈ smallJumps : j ≤ n}` for `n < 256`.
`g1val` is evaluated only at the `28` values of `smooth131`: every other `n < 256` has the
board of the largest of them below `n`. -/
theorem g1val_small (n : ℕ) (hn : n < 256) : g1val n = (smallJumps.filter (· ≤ n)).length := by
  have hsm : ∀ a < 8, ∀ b < 6, weight (a,b) < 256 → weight (a,b) ∈ smooth131 := by
    decide +kernel
  have hv : ∀ m ∈ smooth131, g1val m = (smallJumps.filter (· ≤ m)).length := by
    decide +kernel
  have hjs : ∀ j ∈ smallJumps, j ∈ smooth131 := by decide +kernel
  have h0 : (0 : ℕ) ∈ smooth131 := by decide +kernel
  have hmn := floorIn_le131 n smooth131
  have hboard : board n = board (floorIn131 n smooth131) := by
    ext ⟨a,b⟩
    rw [mem_board_iff, mem_board_iff]
    constructor
    · intro hp
      obtain ⟨ha,hb⟩ := small_coords131 hp hn
      exact le_floorIn131 n smooth131 _ (hsm a ha b hb (by omega)) hp
    · intro hp
      exact hp.trans hmn
  have hmem : floorIn131 n smooth131 ∈ smooth131 := by
    rcases floorIn_mem131 n smooth131 with h|h
    · rw [h]; exact h0
    · exact h
  rw [g1val_congr131 hboard, hv _ hmem]
  congr 1
  apply List.filter_congr
  intro j hj
  simp only [decide_eq_decide]
  exact ⟨fun h => h.trans hmn, le_floorIn131 n smooth131 j (hjs j hj)⟩

/-- Paper Lemma `lem:small`, for `τ`: `τ(n) = #{j ∈ smallJumps : j ≤ n}` for `n < 256`. -/
theorem tau_small (n : ℕ) (hn : n < 256) : tau n = (smallJumps.filter (· ≤ n)).length := by
  rw [count_table131 n hn]
  by_cases h0 : n < 3
  · simp only [if_pos h0]
    exact Nat.le_zero.mp ((tau_mono (show n ≤ 2 by omega)).trans tau_le_2_131)
  simp only [if_neg h0]
  by_cases h1 : n < 9
  · simp only [if_pos h1]
    exact le_antisymm ((tau_mono (show n ≤ 8 by omega)).trans tau_le_8_131)
      (tau_ge_3_131.trans (tau_mono (show 3 ≤ n by omega)))
  simp only [if_neg h1]
  by_cases h2 : n < 18
  · simp only [if_pos h2]
    exact le_antisymm ((tau_mono (show n ≤ 17 by omega)).trans tau_le_17_131)
      (tau_ge_9_131.trans (tau_mono (show 9 ≤ n by omega)))
  simp only [if_neg h2]
  by_cases h3 : n < 27
  · simp only [if_pos h3]
    exact le_antisymm ((tau_mono (show n ≤ 26 by omega)).trans tau_le_26_131)
      (tau_ge_18_131.trans (tau_mono (show 18 ≤ n by omega)))
  simp only [if_neg h3]
  by_cases h4 : n < 54
  · simp only [if_pos h4]
    exact le_antisymm ((tau_mono (show n ≤ 53 by omega)).trans tau_le_53_131)
      (tau_ge_27_131.trans (tau_mono (show 27 ≤ n by omega)))
  simp only [if_neg h4]
  by_cases h5 : n < 81
  · simp only [if_pos h5]
    exact le_antisymm ((tau_mono (show n ≤ 80 by omega)).trans tau_le_80_131)
      (tau_ge_54_131.trans (tau_mono (show 54 ≤ n by omega)))
  simp only [if_neg h5]
  by_cases h6 : n < 108
  · simp only [if_pos h6]
    exact le_antisymm ((tau_mono (show n ≤ 107 by omega)).trans tau_le_107_131)
      (tau_ge_81_131.trans (tau_mono (show 81 ≤ n by omega)))
  simp only [if_neg h6]
  by_cases h7 : n < 192
  · simp only [if_pos h7]
    exact le_antisymm ((tau_mono (show n ≤ 191 by omega)).trans tau_le_191_131)
      (tau_ge_108_131.trans (tau_mono (show 108 ≤ n by omega)))
  simp only [if_neg h7]
  by_cases h8 : n < 243
  · simp only [if_pos h8]
    exact le_antisymm ((tau_mono (show n ≤ 242 by omega)).trans tau_le_242_131)
      (tau_ge_192_131.trans (tau_mono (show 192 ≤ n by omega)))
  simp only [if_neg h8]
  exact le_antisymm ((tau_mono (show n ≤ 255 by omega)).trans tau_le_255_131)
    (tau_ge_243_131.trans (tau_mono (show 243 ≤ n by omega)))

end Erdos168



namespace Erdos168

/-- Paper Theorem `thm:G1` for integers, given the induction step and finite base of the
G1 development for `m ≥ 256`; below `256` it is Lemma `lem:small`. -/
theorem tau_eq_g1val_of_large (hG1 : ∀ m, 256 ≤ m → tau m = g1val m) (n : ℕ) :
    tau n = g1val n := by
  by_cases h : n < 256
  · rw [tau_small n h, g1val_small n h]
  · exact hG1 n (by omega)

/-- Paper Theorem `thm:limit`, assuming Theorem `thm:G1` for `m ≥ 256` (proved in the G1
development): `F(N)/N` tends to an explicit series built from colour counts only. -/
theorem erdos168_part_i_explicit (hG1 : ∀ m, 256 ≤ m → tau m = g1val m) :
    Filter.Tendsto (fun N : ℕ => (F N / N : ℝ)) Filter.atTop
      (nhds (1 - (1/3 : ℝ) * ∑' p : Point,
        ((g1val (weight p) : ℝ) - g1val (weight p - 1)) / weight p)) := by
  have hexplicit (n : ℕ) : g1val n = tau n := (tau_eq_g1val_of_large hG1 n).symm
  simpa only [hexplicit, rho] using tendsto_F_div_rho

end Erdos168

#print axioms Erdos168.erdos168_part_i_explicit
