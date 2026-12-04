import Erdos168.Bridge

/-!
# Erdős Problem 168, part (i): the value of `lim F(N)/N`, with no hypotheses

`F` is the function of formal-conjectures' `ErdosProblems/168.lean`, copied verbatim.
The limit is an explicit series over the 3-smooth numbers `2^a 3^b`: its terms are read off
from `tauExplicit`, which is the nine-jump table below 256 and, from 256 on, the three-colour
count `min_c (N_c - γ_c)` with the two boundary corrections (`g1val`).
-/

open Filter

namespace Erdos168

theorem erdos168_part_i :
    Tendsto (fun N : ℕ => (F N / N : ℝ)) atTop
      (nhds (1 - (1/3 : ℝ) * ∑' p : Point,
        ((tauExplicit (weight p) : ℝ) - tauExplicit (weight p - 1)) / weight p)) :=
  erdos168_part_i_explicit tau_eq_g1val

end Erdos168

#print axioms Erdos168.erdos168_part_i
