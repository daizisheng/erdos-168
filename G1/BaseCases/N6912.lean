import G1.BaseData.N6912
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial6912 : ∀ s : ColumnMask (h6912 0),
    potential6912 0 s ≤ maskCost s := by
  simp only [potential6912,numPotential6912,h6912,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial6912
private theorem step6912_0 : ∀ s : ColumnMask (h6912 0),
    ∀ t : ColumnMask (h6912 1), ColumnLegal s t →
      potential6912 1 t ≤ potential6912 0 s + maskCost t := by
  simp only [potential6912,numPotential6912,h6912,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6912_0
private theorem step6912_1 : ∀ s : ColumnMask (h6912 1),
    ∀ t : ColumnMask (h6912 2), ColumnLegal s t →
      potential6912 2 t ≤ potential6912 1 s + maskCost t := by
  simp only [potential6912,numPotential6912,h6912,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6912_1
private theorem step6912_2 : ∀ s : ColumnMask (h6912 2),
    ∀ t : ColumnMask (h6912 3), ColumnLegal s t →
      potential6912 3 t ≤ potential6912 2 s + maskCost t := by
  simp only [potential6912,numPotential6912,h6912,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6912_2
private theorem step6912_3 : ∀ s : ColumnMask (h6912 3),
    ∀ t : ColumnMask (h6912 4), ColumnLegal s t →
      potential6912 4 t ≤ potential6912 3 s + maskCost t := by
  simp only [potential6912,numPotential6912,h6912,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6912_3
private theorem step6912_4 : ∀ s : ColumnMask (h6912 4),
    ∀ t : ColumnMask (h6912 5), ColumnLegal s t →
      potential6912 5 t ≤ potential6912 4 s + maskCost t := by
  simp only [potential6912,numPotential6912,h6912,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6912_4
private theorem step6912_5 : ∀ s : ColumnMask (h6912 5),
    ∀ t : ColumnMask (h6912 6), ColumnLegal s t →
      potential6912 6 t ≤ potential6912 5 s + maskCost t := by
  simp only [potential6912,numPotential6912,h6912,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6912_5
private theorem step6912_6 : ∀ s : ColumnMask (h6912 6),
    ∀ t : ColumnMask (h6912 7), ColumnLegal s t →
      potential6912 7 t ≤ potential6912 6 s + maskCost t := by
  simp only [potential6912,numPotential6912,h6912,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6912_6
private theorem step6912_7 : ∀ s : ColumnMask (h6912 7),
    ∀ t : ColumnMask (h6912 8), ColumnLegal s t →
      potential6912 8 t ≤ potential6912 7 s + maskCost t := by
  simp only [potential6912,numPotential6912,h6912,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6912_7
private theorem step6912_8 : ∀ s : ColumnMask (h6912 8),
    ∀ t : ColumnMask (h6912 9), ColumnLegal s t →
      potential6912 9 t ≤ potential6912 8 s + maskCost t := by
  simp only [potential6912,numPotential6912,h6912,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6912_8
private theorem step6912_9 : ∀ s : ColumnMask (h6912 9),
    ∀ t : ColumnMask (h6912 10), ColumnLegal s t →
      potential6912 10 t ≤ potential6912 9 s + maskCost t := by
  simp only [potential6912,numPotential6912,h6912,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6912_9
private theorem step6912_10 : ∀ s : ColumnMask (h6912 10),
    ∀ t : ColumnMask (h6912 11), ColumnLegal s t →
      potential6912 11 t ≤ potential6912 10 s + maskCost t := by
  simp only [potential6912,numPotential6912,h6912,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6912_10
private theorem step6912_11 : ∀ s : ColumnMask (h6912 11),
    ∀ t : ColumnMask (h6912 12), ColumnLegal s t →
      potential6912 12 t ≤ potential6912 11 s + maskCost t := by
  simp only [potential6912,numPotential6912,h6912,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6912_11

private theorem steps6912 : ∀ a : Fin 12, ∀ s : ColumnMask (h6912 a.val),
    ∀ t : ColumnMask (h6912 (a.val+1)), ColumnLegal s t →
      potential6912 (a.val+1) t ≤ potential6912 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step6912_0
  · exact step6912_1
  · exact step6912_2
  · exact step6912_3
  · exact step6912_4
  · exact step6912_5
  · exact step6912_6
  · exact step6912_7
  · exact step6912_8
  · exact step6912_9
  · exact step6912_10
  · exact step6912_11

private theorem terminal6912 : ∀ s : ColumnMask (h6912 12),
    21 ≤ potential6912 12 s := by
  simp only [potential6912,numPotential6912,h6912,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_6912 : G1At 6912 := by
  have hh : ∀ a : Fin 13, h6912 a.val = colSize 6912 a.val := by decide
  have hg : g 6912 = 21 := by decide
  have cert : ColumnLowerCertificate 13 h6912 21 :=
    { potential := potential6912
      initial := initial6912
      step := by
        intro a ha s t hl
        exact steps6912 ⟨a,by omega⟩ s t hl
      terminal := terminal6912 }
  apply certificate_g1 (height := h6912) (w := 13) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_6912
end Erdos168G1.BaseCases
