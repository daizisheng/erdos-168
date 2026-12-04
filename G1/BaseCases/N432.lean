import G1.BaseData.N432
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial432 : ∀ s : ColumnMask (h432 0),
    potential432 0 s ≤ maskCost s := by
  simp only [potential432,numPotential432,h432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial432
private theorem step432_0 : ∀ s : ColumnMask (h432 0),
    ∀ t : ColumnMask (h432 1), ColumnLegal s t →
      potential432 1 t ≤ potential432 0 s + maskCost t := by
  simp only [potential432,numPotential432,h432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step432_0
private theorem step432_1 : ∀ s : ColumnMask (h432 1),
    ∀ t : ColumnMask (h432 2), ColumnLegal s t →
      potential432 2 t ≤ potential432 1 s + maskCost t := by
  simp only [potential432,numPotential432,h432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step432_1
private theorem step432_2 : ∀ s : ColumnMask (h432 2),
    ∀ t : ColumnMask (h432 3), ColumnLegal s t →
      potential432 3 t ≤ potential432 2 s + maskCost t := by
  simp only [potential432,numPotential432,h432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step432_2
private theorem step432_3 : ∀ s : ColumnMask (h432 3),
    ∀ t : ColumnMask (h432 4), ColumnLegal s t →
      potential432 4 t ≤ potential432 3 s + maskCost t := by
  simp only [potential432,numPotential432,h432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step432_3
private theorem step432_4 : ∀ s : ColumnMask (h432 4),
    ∀ t : ColumnMask (h432 5), ColumnLegal s t →
      potential432 5 t ≤ potential432 4 s + maskCost t := by
  simp only [potential432,numPotential432,h432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step432_4
private theorem step432_5 : ∀ s : ColumnMask (h432 5),
    ∀ t : ColumnMask (h432 6), ColumnLegal s t →
      potential432 6 t ≤ potential432 5 s + maskCost t := by
  simp only [potential432,numPotential432,h432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step432_5
private theorem step432_6 : ∀ s : ColumnMask (h432 6),
    ∀ t : ColumnMask (h432 7), ColumnLegal s t →
      potential432 7 t ≤ potential432 6 s + maskCost t := by
  simp only [potential432,numPotential432,h432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step432_6
private theorem step432_7 : ∀ s : ColumnMask (h432 7),
    ∀ t : ColumnMask (h432 8), ColumnLegal s t →
      potential432 8 t ≤ potential432 7 s + maskCost t := by
  simp only [potential432,numPotential432,h432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step432_7

private theorem steps432 : ∀ a : Fin 8, ∀ s : ColumnMask (h432 a.val),
    ∀ t : ColumnMask (h432 (a.val+1)), ColumnLegal s t →
      potential432 (a.val+1) t ≤ potential432 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step432_0
  · exact step432_1
  · exact step432_2
  · exact step432_3
  · exact step432_4
  · exact step432_5
  · exact step432_6
  · exact step432_7

private theorem terminal432 : ∀ s : ColumnMask (h432 8),
    10 ≤ potential432 8 s := by
  simp only [potential432,numPotential432,h432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_432 : G1At 432 := by
  have hh : ∀ a : Fin 9, h432 a.val = colSize 432 a.val := by decide
  have hg : g 432 = 10 := by decide
  have cert : ColumnLowerCertificate 9 h432 10 :=
    { potential := potential432
      initial := initial432
      step := by
        intro a ha s t hl
        exact steps432 ⟨a,by omega⟩ s t hl
      terminal := terminal432 }
  apply certificate_g1 (height := h432) (w := 9) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_432
end Erdos168G1.BaseCases
