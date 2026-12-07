import G1.ColumnGeometry
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

namespace Erdos168G1

/-- A certificate table represented as a bit decision tree. It is DATA,
not a proof. This avoids kernel reduction through long array literals. -/
inductive PotentialTree : ℕ → Type
  | leaf (value : ℕ) : PotentialTree 0
  | branch {h : ℕ} (zero one : PotentialTree h) : PotentialTree (h+1)

def PotentialTree.eval : {h : ℕ} → PotentialTree h → ColumnMask h → ℕ
  | 0, .leaf v, _ => v
  | _+1, .branch l r, s => if s 0 then r.eval (Fin.tail s) else l.eval (Fin.tail s)

end Erdos168G1
