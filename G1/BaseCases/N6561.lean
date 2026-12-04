import G1.BaseData.N6561
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial6561 : ∀ s : ColumnMask (h6561 0),
    potential6561 0 s ≤ maskCost s := by
  simp only [potential6561,numPotential6561,h6561,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial6561
private theorem step6561_0 : ∀ s : ColumnMask (h6561 0),
    ∀ t : ColumnMask (h6561 1), ColumnLegal s t →
      potential6561 1 t ≤ potential6561 0 s + maskCost t := by
  simp only [potential6561,numPotential6561,h6561,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6561_0
private theorem step6561_1 : ∀ s : ColumnMask (h6561 1),
    ∀ t : ColumnMask (h6561 2), ColumnLegal s t →
      potential6561 2 t ≤ potential6561 1 s + maskCost t := by
  simp only [potential6561,numPotential6561,h6561,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6561_1
private theorem step6561_2 : ∀ s : ColumnMask (h6561 2),
    ∀ t : ColumnMask (h6561 3), ColumnLegal s t →
      potential6561 3 t ≤ potential6561 2 s + maskCost t := by
  simp only [potential6561,numPotential6561,h6561,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6561_2
private theorem step6561_3 : ∀ s : ColumnMask (h6561 3),
    ∀ t : ColumnMask (h6561 4), ColumnLegal s t →
      potential6561 4 t ≤ potential6561 3 s + maskCost t := by
  simp only [potential6561,numPotential6561,h6561,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6561_3
private theorem step6561_4 : ∀ s : ColumnMask (h6561 4),
    ∀ t : ColumnMask (h6561 5), ColumnLegal s t →
      potential6561 5 t ≤ potential6561 4 s + maskCost t := by
  simp only [potential6561,numPotential6561,h6561,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6561_4
private theorem step6561_5 : ∀ s : ColumnMask (h6561 5),
    ∀ t : ColumnMask (h6561 6), ColumnLegal s t →
      potential6561 6 t ≤ potential6561 5 s + maskCost t := by
  simp only [potential6561,numPotential6561,h6561,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6561_5
private theorem step6561_6 : ∀ s : ColumnMask (h6561 6),
    ∀ t : ColumnMask (h6561 7), ColumnLegal s t →
      potential6561 7 t ≤ potential6561 6 s + maskCost t := by
  simp only [potential6561,numPotential6561,h6561,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6561_6
private theorem step6561_7 : ∀ s : ColumnMask (h6561 7),
    ∀ t : ColumnMask (h6561 8), ColumnLegal s t →
      potential6561 8 t ≤ potential6561 7 s + maskCost t := by
  simp only [potential6561,numPotential6561,h6561,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6561_7
private theorem step6561_8 : ∀ s : ColumnMask (h6561 8),
    ∀ t : ColumnMask (h6561 9), ColumnLegal s t →
      potential6561 9 t ≤ potential6561 8 s + maskCost t := by
  simp only [potential6561,numPotential6561,h6561,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6561_8
private theorem step6561_9 : ∀ s : ColumnMask (h6561 9),
    ∀ t : ColumnMask (h6561 10), ColumnLegal s t →
      potential6561 10 t ≤ potential6561 9 s + maskCost t := by
  simp only [potential6561,numPotential6561,h6561,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6561_9
private theorem step6561_10 : ∀ s : ColumnMask (h6561 10),
    ∀ t : ColumnMask (h6561 11), ColumnLegal s t →
      potential6561 11 t ≤ potential6561 10 s + maskCost t := by
  simp only [potential6561,numPotential6561,h6561,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6561_10
private theorem step6561_11 : ∀ s : ColumnMask (h6561 11),
    ∀ t : ColumnMask (h6561 12), ColumnLegal s t →
      potential6561 12 t ≤ potential6561 11 s + maskCost t := by
  simp only [potential6561,numPotential6561,h6561,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6561_11

private theorem steps6561 : ∀ a : Fin 12, ∀ s : ColumnMask (h6561 a.val),
    ∀ t : ColumnMask (h6561 (a.val+1)), ColumnLegal s t →
      potential6561 (a.val+1) t ≤ potential6561 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step6561_0
  · exact step6561_1
  · exact step6561_2
  · exact step6561_3
  · exact step6561_4
  · exact step6561_5
  · exact step6561_6
  · exact step6561_7
  · exact step6561_8
  · exact step6561_9
  · exact step6561_10
  · exact step6561_11

private theorem terminal6561 : ∀ s : ColumnMask (h6561 12),
    20 ≤ potential6561 12 s := by
  simp only [potential6561,numPotential6561,h6561,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_6561 : G1At 6561 := by
  have hh : ∀ a : Fin 13, h6561 a.val = colSize 6561 a.val := by decide
  have hg : g 6561 = 20 := by decide
  have cert : ColumnLowerCertificate 13 h6561 20 :=
    { potential := potential6561
      initial := initial6561
      step := by
        intro a ha s t hl
        exact steps6561 ⟨a,by omega⟩ s t hl
      terminal := terminal6561 }
  apply certificate_g1 (height := h6561) (w := 13) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_6561
end Erdos168G1.BaseCases
