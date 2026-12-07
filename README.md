# Erdős Problem 168, part (i): a Lean 4 formalization

Jianbo Li, Shisheng Li, Xicheng Yang

Let `F(N)` be the size of the largest subset of `{1, …, N}` containing no set `{n, 2n, 3n}`.
Erdős asked for `lim F(N)/N` and whether it is irrational
([erdosproblems.com/168](https://www.erdosproblems.com/168)).
This repository formalizes an explicit answer to the first question.
**It says nothing about irrationality (part (ii)), which remains open.**

The development follows the accompanying paper,
*An exact formula for the density of sets without {n,2n,3n}*; the table at the end of this
file gives, for each numbered statement of the paper, the Lean declarations that prove it.

## Main theorem

`Erdos168.erdos168_part_i` (`Erdos168/Main.lean`), with no hypotheses (paper Theorem 1.2):

```lean
theorem erdos168_part_i :
    Tendsto (fun N : ℕ => (F N / N : ℝ)) atTop
      (nhds (1 - (1/3 : ℝ) * ∑' p : Point,
        ((g1val (weight p) : ℝ) - g1val (weight p - 1)) / weight p))
```

`F` is copied verbatim from Google DeepMind's
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/168.lean).
`weight (a, b) = 2^a 3^b`, and `g1val n = min_c (N_c − γ_c)`: here `N_c` counts the points
`(a, b)` with `2^a 3^b ≤ n` and `(a + 2b) mod 3 = c`, and the correction `γ_c ∈ {0, 1}`
depends only on the first four row lengths of this board.

`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no added
axiom and no `native_decide` is used.

## The key theorem: τ = g

Graham, Spencer and Witsenhausen (1977) showed that the limit equals
`1 − (1/3) Σ_v (τ(v) − τ(v−1))/v` over the 3-smooth `v`. Here `τ(t)` is the minimum number of
points of the board `{(a,b) : 2^a 3^b ≤ t}` meeting every corner `{(a,b), (a+1,b), (a,b+1)}`.

Chung, Erdős and Graham (2002) conjectured a three-colour formula for `τ`. That formula fails
first at `t = 1536`.

**Paper Theorem 1.1** (`Erdos168.minimum_corner_cover_real_all`, `Erdos168/Bridge.lean`):
for every real `t`, a cover of `D_t` with `g(t)` points exists and every cover has at least
`g(t)` points, where `g = min_c (N_c − γ_c)` has one correction in addition to theirs. For
integers this is `Erdos168.tau_eq_g1val_all : tau n = g1val n`. The `G1/` library proves it for
`t ≥ 256` (`Erdos168G1.g1_real`): a finite base `256 ≤ n ≤ 55296` checked in the kernel from a
certificate, and the induction step for `n > 55296` (Section 6 of the paper). Below 256 both
sides are compared with the table of Lemma 8.1 (`tau_small`, `g1val_small`).

## Layout

| Path | Content |
|---|---|
| `G1/`, `G1.lean` | `τ = g` for `t ≥ 256` (201 modules: 71 of them, about 5600 lines, are the proof, and the other 130 transcribe the finite-base certificate). SHA-256 of every source in `G1_SOURCE_MANIFEST.tsv` |
| `Erdos168/PartI.lean` | GSW decomposition `N − F(N) = Σ τ(N/r)`, `F(N)/N → ρ`, Lemma 8.1 below 256, and `erdos168_part_i_explicit` (with `τ = g` for `t ≥ 256` as a hypothesis) |
| `Erdos168/Bridge.lean` | Checks by `rfl` that both developments use the same definitions, discharges that hypothesis with `Erdos168G1.g1_integer`, and states `τ = g` for every cutoff |
| `Erdos168/Main.lean` | `erdos168_part_i`, hypothesis-free |
| `certificates/` | Finite-base certificate for 256 ≤ n ≤ 55296 (`g1_finite_base_v1.cert`, SHA-256 `34446688…`), the Rust program that produces it and an independent checker |
| `scripts/emit_base_data.py` | Transcribes the certificate into `G1/BaseData/*.lean`, `G1/BaseCases/*.lean`, `G1/FiniteBase.lean` (reproduces the committed files byte for byte) |
| `scripts/build_from_source.py` | Offline module-by-module build against an existing Mathlib |

## Building

Toolchain `leanprover/lean4:v4.29.0-rc6`, Mathlib `921b8d39f71a5c813b526f38e4033417d40b4c3d`.

```
lake exe cache get
lake build
```

`scripts/build_from_source.py` compiles the same modules one by one against an existing Mathlib
build, without network access.

## Correspondence with the paper

Modules are paths without `.lean`. Declarations in `G1/` are in the namespace `Erdos168G1`
(word lemmas in `Erdos168G1.Words`, strip lemmas in `Erdos168G1.Strip`), those in `Erdos168/`
in `Erdos168`. Table 1 of the paper (the corrections of the restricted staircases) has no
separate counterpart; its entries are used inside the declarations for Lemmas 6.1, 6.6, 6.9
and 6.11. The strip of the first three rows is the board `stripBoard n`: in heads 212 and 221
the last point of row 0, which lies in no corner, is left out (paper §5), so the strip has
type A in head 212 and type H in the other heads.

| Paper | Module | Declarations |
|---|---|---|
| Lemma 2.1 (`lem:tau-basic`) | `Erdos168/PartI` | `tau_mono`, `tau_jump_le` |
| Lemma 2.2 (`lem:decomp`) | `Erdos168/PartI` | `task92_component_formula` |
| Proposition 2.4 (`prop:gsw`) | `Erdos168/PartI` | `tendsto_F_div_rho` |
| Lemma 3.1 (`lem:gaps`) | `G1/RowDrops`<br>`G1/ColumnProfile` | `row_gap`<br>`col_gap` |
| Corollary 3.2 (`cor:heads`) | `G1/RowDrops` | `first_three_drops` |
| (`eq:vshapes`) | `G1/ColumnProfile` | `vertical_shapes` |
| (`eq:tails`) | `G1/ExtendedDrops` | `head122_tail`, `head121_221_tail`, `head212_tail` |
| Lemma 3.4 (`lem:upper`) | `G1/RowGeometry`<br>`G1/UpperCovers` | `g_upper`<br>`drop_two_dead` |
| Lemma 4.1 (`lem:restrict`) | `G1/Restrictions` | `restricted_isCover`, `cover_split`, `lower_from_restriction` |
| (`eq:cutDiff`) | `G1/RowBudgets`<br>`G1/ColumnBudgets`<br>`G1/DiagonalCounts` | `row_candidate_difference`<br>`column_candidate_difference`<br>`diagonal_candidate_split` |
| Lemma 4.4 (`lem:bottom`) | `G1/BottomColour`<br>`G1/Board` | `bottom_colour_budget`<br>`original_bottom_colour_budget`, `original_whole_bottom_colour_budget` |
| §5, strips and the cap types A, B, C, H | `G1/ActualStripBound`<br>`G1/ActualVertical`<br>`G1/HorizontalShape` | `HasStripShape`<br>`shape_A`, `shape_B`, `shape_C`<br>`stripBoard`, `shape_A212`, `shape_H` |
| Lemma 5.1 (`lem:charge`) | `G1/StripLocal` | `initial_charge`, `transition_charge` |
| (`eq:telescope`) | `G1/StripLocal` | `telescoping`, `full_rows_lower` |
| Lemma 5.2 (`lem:caps`) | `G1/StripCaps` | `CapLegal`, `cap_bound` |
| Proposition 5.3 (`prop:strip`) | `G1/ActualStripBound`<br>`G1/HorizontalShape` | `actual_capped_strip_lower`<br>`horizontal_strip_lower` |
| Proposition 5.5 (`prop:equality`) | `G1/ActualStripBound`<br>`G1/StripPopulation`<br>`G1/NormalizedCap`<br>`G1/VerticalWord`<br>`G1/HorizontalWord` | `actual_capped_strip_equality`<br>`normalized_actual_columns`<br>`repair_cap_cost`, `normalized_cap_B`, `normalized_cap_C`, `normalized_cap_double`<br>`normalized_vertical`<br>`normalized_horizontal` |
| (`eq:grammar`) | `G1/StripNormalization` | `normalized_valid` |
| Lemma 5.6 (`lem:identities`), (`eq:id1`)–(`eq:id3`) | `G1/WordCounts`<br>`G1/PeriodicWords` | `lr_identity`, `lm_identity`<br>`forced_identity` |
| Lemma 5.7 (`lem:blocks`) | `G1/PartialBlockGrammar`<br>`G1/BlockGrammar` | `partial_blocks_decompose`<br>`balanced_one_switch` |
| Lemma 5.8 (`lem:literal`) | `G1/VerticalWord` | `original_vertical_singletons` |
| Lemma 5.9 (`lem:crossing`) | `G1/StripBoundary`<br>`G1/HorizontalCrossings`<br>`G1/CrossingExhaustion` | `outside_forced`, `double_cap_crossing`<br>`horizontal_internal_M_forced`, `horizontal_crossing_count`<br>`horizontal_crossing_exhaustion` |
| Lemma 5.10 (`lem:periodic`) | `G1/HorizontalPeriodicTrace` | `periodic_M_forced`, `initial_M_periodic_forced` |
| §6.1, the cuts used | `G1/InductionRanges` | `inductionCuts`, `induction_cut_in_range` |
| (`eq:hstrip`) | `G1/HorizontalShape` | `horizontal_strip_lower` |
| Lemma 6.1 (`lem:hinc`) | `G1/HorizontalIncrements`<br>`G1/HorizontalFailure` | `horizontal_121_221_candidate`, `horizontal_122_candidate`, `horizontal_212_raw`<br>`horizontal_increment` |
| Proposition 6.2 (`prop:lossless`) | `G1/LosslessRecurrence` | `head121_221_lower_recurrence`, `head121_221_lower` |
| Lemma 6.3 (`lem:hfail`) | `G1/HorizontalFailure` | `horizontal_failure` |
| §6.4, `Y∖Q₀,₃ = Y∩S` | `G1/HorizontalShape` | `strip_cover_at_equality` |
| (`eq:Xw`), (`eq:Mforce`), (`eq:Mforce2`) | `G1/HorizontalWord`<br>`G1/HorizontalCrossings`<br>`G1/PeriodicWords` | `normalized_horizontal`<br>`horizontal_crossing_count`<br>`forced_identity` |
| Lemma 6.4 (`lem:rowbudget`) | `G1/RowBudgets`<br>`G1/FourthRowBudget` | `same_cover_horizontal_budget`<br>`head212_fourth_row_bound` |
| Lemma 6.5 (`lem:nocolour`) | `G1/HorizontalFailure`<br>`G1/Head122BottomColour` | `head212_no_bottom_colour`<br>`head122_no_bottom_colour` |
| Lemma 6.6 (`lem:212budget`) | `G1/Head212Budget` | `head212_B02_bound`, `head212_B04_bound`, `head212_budget` |
| Lemma 6.7 (`lem:212words`) | `G1/PeriodicWords` | `periodic_words` |
| Proposition 6.8 (`prop:212`) | `G1/Head212` | `head212_lower` |
| Lemma 6.9 (`lem:122counts`) | `G1/HorizontalBudgetApplication`<br>`G1/BlockGrammar` | `head122_budget_survivor`<br>`balanced_one_switch` |
| Proposition 6.10 (`prop:vertical`) | `G1/ActualVertical`<br>`G1/VerticalBudgetApplication`<br>`G1/VerticalLanguage`<br>`G1/OriginalVerticalTrace`<br>`G1/DiagonalMinimum` | `vertical_failure`<br>`vertical_budget_survivors`<br>`vertical_forms_trace`<br>`first_failure_vertical_trace`<br>`failure_first_column_population` |
| Lemma 6.11 (`lem:fourth`) | `G1/DiagonalMinimum`<br>`G1/Head122FourthBudget` | `head122_diagonal_minimum`<br>`head122_z_cornerless`, `head122_fourth_budget` |
| Proposition 6.12 (`prop:122`) | `G1/Head122` | `head122_lower` |
| Theorem 6.13 (`thm:step`) | `G1/LargeStep` | `g1_large_step` |
| Proposition 7.1 (`prop:base`) | `G1/FiniteBase`<br>`G1/Thresholds` | `finite_base`<br>`fill_threshold_gaps` |
| Lemma 7.3 (`lem:cert`) | `G1/ColumnCertificate`<br>`G1/TreeCertificate` | `column_certificate_sound`<br>`tree_initial_sound`, `tree_step_sound`, `tree_terminal_sound` |
| Lemma 8.1 (`lem:small`) | `Erdos168/PartI` | `tau_small`, `g1val_small` |
| Theorem 1.1 (`thm:G1`) | `G1/Thresholds`<br>`G1/Complete`<br>`Erdos168/Bridge` | `g1_from_base_and_step`<br>`g1_integer`, `g1_real`<br>`tau_eq_g1val_all`, `g1At_all`, `minimum_corner_cover_real_all` |
| Theorem 1.2 (`thm:limit`) | `Erdos168/PartI`<br>`Erdos168/Main` | `erdos168_part_i_explicit`<br>`erdos168_part_i` |

## Credits

The literature is GSW 1977 and Chung–Erdős–Graham 2002. Boris Alexeev found the first failure
of the 2002 formula, and Sean Eberhard computed the decimal value. See the accompanying paper
for full acknowledgments.
