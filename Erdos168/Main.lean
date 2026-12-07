import Erdos168.Bridge

/-!
# Erdős Problem 168, part (i): the value of `lim F(N)/N`, with no hypotheses

`F` is the function of formal-conjectures' `ErdosProblems/168.lean`, copied verbatim.
The limit is an explicit series over the 3-smooth numbers `2^a 3^b` (paper Theorem
`thm:limit`): its terms are read off from `g1val`, the three-colour count
`g = min_c (N_c - γ_c)` with the two boundary corrections, for every cutoff.
-/

open Filter

namespace Erdos168

theorem erdos168_part_i :
    Tendsto (fun N : ℕ => (F N / N : ℝ)) atTop
      (nhds (1 - (1/3 : ℝ) * ∑' p : Point,
        ((g1val (weight p) : ℝ) - g1val (weight p - 1)) / weight p)) :=
  erdos168_part_i_explicit tau_eq_g1val

end Erdos168

#print axioms Erdos168.erdos168_part_i
