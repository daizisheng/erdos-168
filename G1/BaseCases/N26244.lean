import G1.BaseData.N26244
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial26244 : ∀ s : ColumnMask (h26244 0),
    potential26244 0 s ≤ maskCost s := by
  simp only [potential26244,numPotential26244,h26244,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial26244
private theorem step26244_0 : ∀ s : ColumnMask (h26244 0),
    ∀ t : ColumnMask (h26244 1), ColumnLegal s t →
      potential26244 1 t ≤ potential26244 0 s + maskCost t := by
  simp only [potential26244,numPotential26244,h26244,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step26244_0
private theorem step26244_1 : ∀ s : ColumnMask (h26244 1),
    ∀ t : ColumnMask (h26244 2), ColumnLegal s t →
      potential26244 2 t ≤ potential26244 1 s + maskCost t := by
  simp only [potential26244,numPotential26244,h26244,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step26244_1
private theorem step26244_2 : ∀ s : ColumnMask (h26244 2),
    ∀ t : ColumnMask (h26244 3), ColumnLegal s t →
      potential26244 3 t ≤ potential26244 2 s + maskCost t := by
  simp only [potential26244,numPotential26244,h26244,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step26244_2
private theorem step26244_3 : ∀ s : ColumnMask (h26244 3),
    ∀ t : ColumnMask (h26244 4), ColumnLegal s t →
      potential26244 4 t ≤ potential26244 3 s + maskCost t := by
  simp only [potential26244,numPotential26244,h26244,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step26244_3
private theorem step26244_4 : ∀ s : ColumnMask (h26244 4),
    ∀ t : ColumnMask (h26244 5), ColumnLegal s t →
      potential26244 5 t ≤ potential26244 4 s + maskCost t := by
  simp only [potential26244,numPotential26244,h26244,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step26244_4
private theorem step26244_5 : ∀ s : ColumnMask (h26244 5),
    ∀ t : ColumnMask (h26244 6), ColumnLegal s t →
      potential26244 6 t ≤ potential26244 5 s + maskCost t := by
  simp only [potential26244,numPotential26244,h26244,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step26244_5
private theorem step26244_6 : ∀ s : ColumnMask (h26244 6),
    ∀ t : ColumnMask (h26244 7), ColumnLegal s t →
      potential26244 7 t ≤ potential26244 6 s + maskCost t := by
  simp only [potential26244,numPotential26244,h26244,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step26244_6
private theorem step26244_7 : ∀ s : ColumnMask (h26244 7),
    ∀ t : ColumnMask (h26244 8), ColumnLegal s t →
      potential26244 8 t ≤ potential26244 7 s + maskCost t := by
  simp only [potential26244,numPotential26244,h26244,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step26244_7
private theorem step26244_8 : ∀ s : ColumnMask (h26244 8),
    ∀ t : ColumnMask (h26244 9), ColumnLegal s t →
      potential26244 9 t ≤ potential26244 8 s + maskCost t := by
  simp only [potential26244,numPotential26244,h26244,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step26244_8
private theorem step26244_9 : ∀ s : ColumnMask (h26244 9),
    ∀ t : ColumnMask (h26244 10), ColumnLegal s t →
      potential26244 10 t ≤ potential26244 9 s + maskCost t := by
  simp only [potential26244,numPotential26244,h26244,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step26244_9
private theorem step26244_10 : ∀ s : ColumnMask (h26244 10),
    ∀ t : ColumnMask (h26244 11), ColumnLegal s t →
      potential26244 11 t ≤ potential26244 10 s + maskCost t := by
  simp only [potential26244,numPotential26244,h26244,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step26244_10
private theorem step26244_11 : ∀ s : ColumnMask (h26244 11),
    ∀ t : ColumnMask (h26244 12), ColumnLegal s t →
      potential26244 12 t ≤ potential26244 11 s + maskCost t := by
  simp only [potential26244,numPotential26244,h26244,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step26244_11
private theorem step26244_12 : ∀ s : ColumnMask (h26244 12),
    ∀ t : ColumnMask (h26244 13), ColumnLegal s t →
      potential26244 13 t ≤ potential26244 12 s + maskCost t := by
  simp only [potential26244,numPotential26244,h26244,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step26244_12
private theorem step26244_13 : ∀ s : ColumnMask (h26244 13),
    ∀ t : ColumnMask (h26244 14), ColumnLegal s t →
      potential26244 14 t ≤ potential26244 13 s + maskCost t := by
  simp only [potential26244,numPotential26244,h26244,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step26244_13

private theorem steps26244 : ∀ a : Fin 14, ∀ s : ColumnMask (h26244 a.val),
    ∀ t : ColumnMask (h26244 (a.val+1)), ColumnLegal s t →
      potential26244 (a.val+1) t ≤ potential26244 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step26244_0
  · exact step26244_1
  · exact step26244_2
  · exact step26244_3
  · exact step26244_4
  · exact step26244_5
  · exact step26244_6
  · exact step26244_7
  · exact step26244_8
  · exact step26244_9
  · exact step26244_10
  · exact step26244_11
  · exact step26244_12
  · exact step26244_13

private theorem terminal26244 : ∀ s : ColumnMask (h26244 14),
    26 ≤ potential26244 14 s := by
  simp only [potential26244,numPotential26244,h26244,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_26244 : G1At 26244 := by
  have hh : ∀ a : Fin 15, h26244 a.val = colSize 26244 a.val := by decide
  have hg : g 26244 = 26 := by decide
  have cert : ColumnLowerCertificate 15 h26244 26 :=
    { potential := potential26244
      initial := initial26244
      step := by
        intro a ha s t hl
        exact steps26244 ⟨a,by omega⟩ s t hl
      terminal := terminal26244 }
  apply certificate_g1 (height := h26244) (w := 15) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_26244
end Erdos168G1.BaseCases
