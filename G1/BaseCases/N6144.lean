import G1.BaseData.N6144
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial6144 : ∀ s : ColumnMask (h6144 0),
    potential6144 0 s ≤ maskCost s := by
  simp only [potential6144,numPotential6144,h6144,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial6144
private theorem step6144_0 : ∀ s : ColumnMask (h6144 0),
    ∀ t : ColumnMask (h6144 1), ColumnLegal s t →
      potential6144 1 t ≤ potential6144 0 s + maskCost t := by
  simp only [potential6144,numPotential6144,h6144,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6144_0
private theorem step6144_1 : ∀ s : ColumnMask (h6144 1),
    ∀ t : ColumnMask (h6144 2), ColumnLegal s t →
      potential6144 2 t ≤ potential6144 1 s + maskCost t := by
  simp only [potential6144,numPotential6144,h6144,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6144_1
private theorem step6144_2 : ∀ s : ColumnMask (h6144 2),
    ∀ t : ColumnMask (h6144 3), ColumnLegal s t →
      potential6144 3 t ≤ potential6144 2 s + maskCost t := by
  simp only [potential6144,numPotential6144,h6144,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6144_2
private theorem step6144_3 : ∀ s : ColumnMask (h6144 3),
    ∀ t : ColumnMask (h6144 4), ColumnLegal s t →
      potential6144 4 t ≤ potential6144 3 s + maskCost t := by
  simp only [potential6144,numPotential6144,h6144,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6144_3
private theorem step6144_4 : ∀ s : ColumnMask (h6144 4),
    ∀ t : ColumnMask (h6144 5), ColumnLegal s t →
      potential6144 5 t ≤ potential6144 4 s + maskCost t := by
  simp only [potential6144,numPotential6144,h6144,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6144_4
private theorem step6144_5 : ∀ s : ColumnMask (h6144 5),
    ∀ t : ColumnMask (h6144 6), ColumnLegal s t →
      potential6144 6 t ≤ potential6144 5 s + maskCost t := by
  simp only [potential6144,numPotential6144,h6144,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6144_5
private theorem step6144_6 : ∀ s : ColumnMask (h6144 6),
    ∀ t : ColumnMask (h6144 7), ColumnLegal s t →
      potential6144 7 t ≤ potential6144 6 s + maskCost t := by
  simp only [potential6144,numPotential6144,h6144,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6144_6
private theorem step6144_7 : ∀ s : ColumnMask (h6144 7),
    ∀ t : ColumnMask (h6144 8), ColumnLegal s t →
      potential6144 8 t ≤ potential6144 7 s + maskCost t := by
  simp only [potential6144,numPotential6144,h6144,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6144_7
private theorem step6144_8 : ∀ s : ColumnMask (h6144 8),
    ∀ t : ColumnMask (h6144 9), ColumnLegal s t →
      potential6144 9 t ≤ potential6144 8 s + maskCost t := by
  simp only [potential6144,numPotential6144,h6144,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6144_8
private theorem step6144_9 : ∀ s : ColumnMask (h6144 9),
    ∀ t : ColumnMask (h6144 10), ColumnLegal s t →
      potential6144 10 t ≤ potential6144 9 s + maskCost t := by
  simp only [potential6144,numPotential6144,h6144,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6144_9
private theorem step6144_10 : ∀ s : ColumnMask (h6144 10),
    ∀ t : ColumnMask (h6144 11), ColumnLegal s t →
      potential6144 11 t ≤ potential6144 10 s + maskCost t := by
  simp only [potential6144,numPotential6144,h6144,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6144_10
private theorem step6144_11 : ∀ s : ColumnMask (h6144 11),
    ∀ t : ColumnMask (h6144 12), ColumnLegal s t →
      potential6144 12 t ≤ potential6144 11 s + maskCost t := by
  simp only [potential6144,numPotential6144,h6144,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step6144_11

private theorem steps6144 : ∀ a : Fin 12, ∀ s : ColumnMask (h6144 a.val),
    ∀ t : ColumnMask (h6144 (a.val+1)), ColumnLegal s t →
      potential6144 (a.val+1) t ≤ potential6144 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step6144_0
  · exact step6144_1
  · exact step6144_2
  · exact step6144_3
  · exact step6144_4
  · exact step6144_5
  · exact step6144_6
  · exact step6144_7
  · exact step6144_8
  · exact step6144_9
  · exact step6144_10
  · exact step6144_11

private theorem terminal6144 : ∀ s : ColumnMask (h6144 12),
    19 ≤ potential6144 12 s := by
  simp only [potential6144,numPotential6144,h6144,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_6144 : G1At 6144 := by
  have hh : ∀ a : Fin 13, h6144 a.val = colSize 6144 a.val := by decide
  have hg : g 6144 = 19 := by decide
  have cert : ColumnLowerCertificate 13 h6144 19 :=
    { potential := potential6144
      initial := initial6144
      step := by
        intro a ha s t hl
        exact steps6144 ⟨a,by omega⟩ s t hl
      terminal := terminal6144 }
  apply certificate_g1 (height := h6144) (w := 13) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_6144
end Erdos168G1.BaseCases
