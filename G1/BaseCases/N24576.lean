import G1.BaseData.N24576
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial24576 : ∀ s : ColumnMask (h24576 0),
    potential24576 0 s ≤ maskCost s := by
  simp only [potential24576,numPotential24576,h24576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial24576
private theorem step24576_0 : ∀ s : ColumnMask (h24576 0),
    ∀ t : ColumnMask (h24576 1), ColumnLegal s t →
      potential24576 1 t ≤ potential24576 0 s + maskCost t := by
  simp only [potential24576,numPotential24576,h24576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step24576_0
private theorem step24576_1 : ∀ s : ColumnMask (h24576 1),
    ∀ t : ColumnMask (h24576 2), ColumnLegal s t →
      potential24576 2 t ≤ potential24576 1 s + maskCost t := by
  simp only [potential24576,numPotential24576,h24576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step24576_1
private theorem step24576_2 : ∀ s : ColumnMask (h24576 2),
    ∀ t : ColumnMask (h24576 3), ColumnLegal s t →
      potential24576 3 t ≤ potential24576 2 s + maskCost t := by
  simp only [potential24576,numPotential24576,h24576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step24576_2
private theorem step24576_3 : ∀ s : ColumnMask (h24576 3),
    ∀ t : ColumnMask (h24576 4), ColumnLegal s t →
      potential24576 4 t ≤ potential24576 3 s + maskCost t := by
  simp only [potential24576,numPotential24576,h24576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step24576_3
private theorem step24576_4 : ∀ s : ColumnMask (h24576 4),
    ∀ t : ColumnMask (h24576 5), ColumnLegal s t →
      potential24576 5 t ≤ potential24576 4 s + maskCost t := by
  simp only [potential24576,numPotential24576,h24576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step24576_4
private theorem step24576_5 : ∀ s : ColumnMask (h24576 5),
    ∀ t : ColumnMask (h24576 6), ColumnLegal s t →
      potential24576 6 t ≤ potential24576 5 s + maskCost t := by
  simp only [potential24576,numPotential24576,h24576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step24576_5
private theorem step24576_6 : ∀ s : ColumnMask (h24576 6),
    ∀ t : ColumnMask (h24576 7), ColumnLegal s t →
      potential24576 7 t ≤ potential24576 6 s + maskCost t := by
  simp only [potential24576,numPotential24576,h24576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step24576_6
private theorem step24576_7 : ∀ s : ColumnMask (h24576 7),
    ∀ t : ColumnMask (h24576 8), ColumnLegal s t →
      potential24576 8 t ≤ potential24576 7 s + maskCost t := by
  simp only [potential24576,numPotential24576,h24576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step24576_7
private theorem step24576_8 : ∀ s : ColumnMask (h24576 8),
    ∀ t : ColumnMask (h24576 9), ColumnLegal s t →
      potential24576 9 t ≤ potential24576 8 s + maskCost t := by
  simp only [potential24576,numPotential24576,h24576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step24576_8
private theorem step24576_9 : ∀ s : ColumnMask (h24576 9),
    ∀ t : ColumnMask (h24576 10), ColumnLegal s t →
      potential24576 10 t ≤ potential24576 9 s + maskCost t := by
  simp only [potential24576,numPotential24576,h24576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step24576_9
private theorem step24576_10 : ∀ s : ColumnMask (h24576 10),
    ∀ t : ColumnMask (h24576 11), ColumnLegal s t →
      potential24576 11 t ≤ potential24576 10 s + maskCost t := by
  simp only [potential24576,numPotential24576,h24576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step24576_10
private theorem step24576_11 : ∀ s : ColumnMask (h24576 11),
    ∀ t : ColumnMask (h24576 12), ColumnLegal s t →
      potential24576 12 t ≤ potential24576 11 s + maskCost t := by
  simp only [potential24576,numPotential24576,h24576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step24576_11
private theorem step24576_12 : ∀ s : ColumnMask (h24576 12),
    ∀ t : ColumnMask (h24576 13), ColumnLegal s t →
      potential24576 13 t ≤ potential24576 12 s + maskCost t := by
  simp only [potential24576,numPotential24576,h24576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step24576_12
private theorem step24576_13 : ∀ s : ColumnMask (h24576 13),
    ∀ t : ColumnMask (h24576 14), ColumnLegal s t →
      potential24576 14 t ≤ potential24576 13 s + maskCost t := by
  simp only [potential24576,numPotential24576,h24576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step24576_13

private theorem steps24576 : ∀ a : Fin 14, ∀ s : ColumnMask (h24576 a.val),
    ∀ t : ColumnMask (h24576 (a.val+1)), ColumnLegal s t →
      potential24576 (a.val+1) t ≤ potential24576 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step24576_0
  · exact step24576_1
  · exact step24576_2
  · exact step24576_3
  · exact step24576_4
  · exact step24576_5
  · exact step24576_6
  · exact step24576_7
  · exact step24576_8
  · exact step24576_9
  · exact step24576_10
  · exact step24576_11
  · exact step24576_12
  · exact step24576_13

private theorem terminal24576 : ∀ s : ColumnMask (h24576 14),
    26 ≤ potential24576 14 s := by
  simp only [potential24576,numPotential24576,h24576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_24576 : G1At 24576 := by
  have hh : ∀ a : Fin 15, h24576 a.val = colSize 24576 a.val := by decide
  have hg : g 24576 = 26 := by decide
  have cert : ColumnLowerCertificate 15 h24576 26 :=
    { potential := potential24576
      initial := initial24576
      step := by
        intro a ha s t hl
        exact steps24576 ⟨a,by omega⟩ s t hl
      terminal := terminal24576 }
  apply certificate_g1 (height := h24576) (w := 15) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_24576
end Erdos168G1.BaseCases
