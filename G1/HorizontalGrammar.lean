import G1.WordPositions
import Mathlib.Tactic.NormNum

namespace Erdos168G1.Words
open Letter

theorem last_append_nonempty (a : Letter) (u v : List Letter) (hv : v≠[]) :
    last a (u++v)=last a v := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    cases he : bs++v with
    | nil => have hh := List.append_eq_nil_iff.mp he; exact False.elim (hv hh.2)
    | cons c cs => simpa only [List.cons_append,he,last] using ih

end Erdos168G1.Words
