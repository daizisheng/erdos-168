import G1.BaseData.N18432
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial18432 : ∀ s : ColumnMask (h18432 0),
    potential18432 0 s ≤ maskCost s := by
  simp only [potential18432,numPotential18432,h18432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial18432
private theorem step18432_0 : ∀ s : ColumnMask (h18432 0),
    ∀ t : ColumnMask (h18432 1), ColumnLegal s t →
      potential18432 1 t ≤ potential18432 0 s + maskCost t := by
  simp only [potential18432,numPotential18432,h18432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step18432_0
private theorem step18432_1 : ∀ s : ColumnMask (h18432 1),
    ∀ t : ColumnMask (h18432 2), ColumnLegal s t →
      potential18432 2 t ≤ potential18432 1 s + maskCost t := by
  simp only [potential18432,numPotential18432,h18432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step18432_1
private theorem step18432_2 : ∀ s : ColumnMask (h18432 2),
    ∀ t : ColumnMask (h18432 3), ColumnLegal s t →
      potential18432 3 t ≤ potential18432 2 s + maskCost t := by
  simp only [potential18432,numPotential18432,h18432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step18432_2
private theorem step18432_3 : ∀ s : ColumnMask (h18432 3),
    ∀ t : ColumnMask (h18432 4), ColumnLegal s t →
      potential18432 4 t ≤ potential18432 3 s + maskCost t := by
  simp only [potential18432,numPotential18432,h18432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step18432_3
private theorem step18432_4 : ∀ s : ColumnMask (h18432 4),
    ∀ t : ColumnMask (h18432 5), ColumnLegal s t →
      potential18432 5 t ≤ potential18432 4 s + maskCost t := by
  simp only [potential18432,numPotential18432,h18432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step18432_4
private theorem step18432_5 : ∀ s : ColumnMask (h18432 5),
    ∀ t : ColumnMask (h18432 6), ColumnLegal s t →
      potential18432 6 t ≤ potential18432 5 s + maskCost t := by
  simp only [potential18432,numPotential18432,h18432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step18432_5
private theorem step18432_6 : ∀ s : ColumnMask (h18432 6),
    ∀ t : ColumnMask (h18432 7), ColumnLegal s t →
      potential18432 7 t ≤ potential18432 6 s + maskCost t := by
  simp only [potential18432,numPotential18432,h18432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step18432_6
private theorem step18432_7 : ∀ s : ColumnMask (h18432 7),
    ∀ t : ColumnMask (h18432 8), ColumnLegal s t →
      potential18432 8 t ≤ potential18432 7 s + maskCost t := by
  simp only [potential18432,numPotential18432,h18432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step18432_7
private theorem step18432_8 : ∀ s : ColumnMask (h18432 8),
    ∀ t : ColumnMask (h18432 9), ColumnLegal s t →
      potential18432 9 t ≤ potential18432 8 s + maskCost t := by
  simp only [potential18432,numPotential18432,h18432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step18432_8
private theorem step18432_9 : ∀ s : ColumnMask (h18432 9),
    ∀ t : ColumnMask (h18432 10), ColumnLegal s t →
      potential18432 10 t ≤ potential18432 9 s + maskCost t := by
  simp only [potential18432,numPotential18432,h18432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step18432_9
private theorem step18432_10 : ∀ s : ColumnMask (h18432 10),
    ∀ t : ColumnMask (h18432 11), ColumnLegal s t →
      potential18432 11 t ≤ potential18432 10 s + maskCost t := by
  simp only [potential18432,numPotential18432,h18432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step18432_10
private theorem step18432_11 : ∀ s : ColumnMask (h18432 11),
    ∀ t : ColumnMask (h18432 12), ColumnLegal s t →
      potential18432 12 t ≤ potential18432 11 s + maskCost t := by
  simp only [potential18432,numPotential18432,h18432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step18432_11
private theorem step18432_12 : ∀ s : ColumnMask (h18432 12),
    ∀ t : ColumnMask (h18432 13), ColumnLegal s t →
      potential18432 13 t ≤ potential18432 12 s + maskCost t := by
  simp only [potential18432,numPotential18432,h18432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step18432_12
private theorem step18432_13 : ∀ s : ColumnMask (h18432 13),
    ∀ t : ColumnMask (h18432 14), ColumnLegal s t →
      potential18432 14 t ≤ potential18432 13 s + maskCost t := by
  simp only [potential18432,numPotential18432,h18432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step18432_13

private theorem steps18432 : ∀ a : Fin 14, ∀ s : ColumnMask (h18432 a.val),
    ∀ t : ColumnMask (h18432 (a.val+1)), ColumnLegal s t →
      potential18432 (a.val+1) t ≤ potential18432 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step18432_0
  · exact step18432_1
  · exact step18432_2
  · exact step18432_3
  · exact step18432_4
  · exact step18432_5
  · exact step18432_6
  · exact step18432_7
  · exact step18432_8
  · exact step18432_9
  · exact step18432_10
  · exact step18432_11
  · exact step18432_12
  · exact step18432_13

private theorem terminal18432 : ∀ s : ColumnMask (h18432 14),
    25 ≤ potential18432 14 s := by
  simp only [potential18432,numPotential18432,h18432,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_18432 : G1At 18432 := by
  have hh : ∀ a : Fin 15, h18432 a.val = colSize 18432 a.val := by decide
  have hg : g 18432 = 25 := by decide
  have cert : ColumnLowerCertificate 15 h18432 25 :=
    { potential := potential18432
      initial := initial18432
      step := by
        intro a ha s t hl
        exact steps18432 ⟨a,by omega⟩ s t hl
      terminal := terminal18432 }
  apply certificate_g1 (height := h18432) (w := 15) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_18432
end Erdos168G1.BaseCases
