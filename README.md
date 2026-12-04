# Erdős Problem 168, part (i): a Lean 4 formalization

Jianbo Li, Shisheng Li, Xicheng Yang

Let `F(N)` be the size of the largest subset of `{1, …, N}` containing no set `{n, 2n, 3n}`.
Erdős asked for `lim F(N)/N` and whether it is irrational
([erdosproblems.com/168](https://www.erdosproblems.com/168)).
This repository formalizes an explicit answer to the first question.
**It says nothing about irrationality (part (ii)), which remains open.**

## Main theorem

`Erdos168.erdos168_part_i` (`Erdos168/Main.lean`), with no hypotheses:

```lean
theorem erdos168_part_i :
    Tendsto (fun N : ℕ => (F N / N : ℝ)) atTop
      (nhds (1 - (1/3 : ℝ) * ∑' p : Point,
        ((tauExplicit (weight p) : ℝ) - tauExplicit (weight p - 1)) / weight p))
```

`F` is copied verbatim from Google DeepMind's
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/168.lean).
`weight (a, b) = 2^a 3^b`, and `tauExplicit n` is a closed formula:

* for `n < 256` it counts how many of 3, 9, 18, 27, 54, 81, 108, 192, 243 are `≤ n`;
* for `n ≥ 256` it is `min_c (N_c − γ_c)`. Here `N_c` counts the points `(a, b)` with
  `2^a 3^b ≤ n` and `(a + 2b) mod 3 = c`. The correction `γ_c ∈ {0, 1}` depends only on the
  first four row lengths of this board.

`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no added
axiom and no `native_decide` is used.

## The key theorem: G1

Graham, Spencer and Witsenhausen (1977) showed that the limit equals
`1 − (1/3) Σ_v (τ(v) − τ(v−1))/v` over the 3-smooth `v`. Here `τ(n)` is the minimum number of
points of the board `{(a,b) : 2^a 3^b ≤ n}` meeting every corner `{(a,b), (a+1,b), (a,b+1)}`.

Chung, Erdős and Graham (2002) conjectured a three-colour formula for `τ`. That formula fails
first at `n = 1536`.

**G1** (`Erdos168G1.g1_real`, directory `G1/`): for every real `t ≥ 256`, `τ(t) = min_c (N_c − γ_c)`,
with one correction in addition to theirs.

## Layout

| Path | Content |
|---|---|
| `G1/`, `G1.lean` | The G1 theorem (204 modules), unchanged. SHA-256 of every source in `G1_SOURCE_MANIFEST.tsv` |
| `Erdos168/PartI.lean` | GSW decomposition `N − F(N) = Σ τ(N/r)`, `F(N)/N → ρ`, the table below 256, and `erdos168_part_i_explicit` (with G1 as a hypothesis) |
| `Erdos168/Bridge.lean` | Checks by `rfl` that both developments use the same definitions, and discharges that hypothesis with `Erdos168G1.g1_integer` |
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

## Credits

The literature is GSW 1977 and Chung–Erdős–Graham 2002. Boris Alexeev found the first failure
of the 2002 formula, and Sean Eberhard computed the decimal value. See the accompanying paper,
*An exact formula for the density of sets without {n,2n,3n}*, for full acknowledgments.
