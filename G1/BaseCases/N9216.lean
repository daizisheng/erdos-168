import G1.BaseData.N9216
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial9216 : ∀ s : ColumnMask (h9216 0),
    potential9216 0 s ≤ maskCost s := by
  simp only [potential9216,numPotential9216,h9216,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial9216
private theorem step9216_0 : ∀ s : ColumnMask (h9216 0),
    ∀ t : ColumnMask (h9216 1), ColumnLegal s t →
      potential9216 1 t ≤ potential9216 0 s + maskCost t := by
  simp only [potential9216,numPotential9216,h9216,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step9216_0
private theorem step9216_1 : ∀ s : ColumnMask (h9216 1),
    ∀ t : ColumnMask (h9216 2), ColumnLegal s t →
      potential9216 2 t ≤ potential9216 1 s + maskCost t := by
  simp only [potential9216,numPotential9216,h9216,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step9216_1
private theorem step9216_2 : ∀ s : ColumnMask (h9216 2),
    ∀ t : ColumnMask (h9216 3), ColumnLegal s t →
      potential9216 3 t ≤ potential9216 2 s + maskCost t := by
  simp only [potential9216,numPotential9216,h9216,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step9216_2
private theorem step9216_3 : ∀ s : ColumnMask (h9216 3),
    ∀ t : ColumnMask (h9216 4), ColumnLegal s t →
      potential9216 4 t ≤ potential9216 3 s + maskCost t := by
  simp only [potential9216,numPotential9216,h9216,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step9216_3
private theorem step9216_4 : ∀ s : ColumnMask (h9216 4),
    ∀ t : ColumnMask (h9216 5), ColumnLegal s t →
      potential9216 5 t ≤ potential9216 4 s + maskCost t := by
  simp only [potential9216,numPotential9216,h9216,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step9216_4
private theorem step9216_5 : ∀ s : ColumnMask (h9216 5),
    ∀ t : ColumnMask (h9216 6), ColumnLegal s t →
      potential9216 6 t ≤ potential9216 5 s + maskCost t := by
  simp only [potential9216,numPotential9216,h9216,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step9216_5
private theorem step9216_6 : ∀ s : ColumnMask (h9216 6),
    ∀ t : ColumnMask (h9216 7), ColumnLegal s t →
      potential9216 7 t ≤ potential9216 6 s + maskCost t := by
  simp only [potential9216,numPotential9216,h9216,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step9216_6
private theorem step9216_7 : ∀ s : ColumnMask (h9216 7),
    ∀ t : ColumnMask (h9216 8), ColumnLegal s t →
      potential9216 8 t ≤ potential9216 7 s + maskCost t := by
  simp only [potential9216,numPotential9216,h9216,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step9216_7
private theorem step9216_8 : ∀ s : ColumnMask (h9216 8),
    ∀ t : ColumnMask (h9216 9), ColumnLegal s t →
      potential9216 9 t ≤ potential9216 8 s + maskCost t := by
  simp only [potential9216,numPotential9216,h9216,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step9216_8
private theorem step9216_9 : ∀ s : ColumnMask (h9216 9),
    ∀ t : ColumnMask (h9216 10), ColumnLegal s t →
      potential9216 10 t ≤ potential9216 9 s + maskCost t := by
  simp only [potential9216,numPotential9216,h9216,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step9216_9
private theorem step9216_10 : ∀ s : ColumnMask (h9216 10),
    ∀ t : ColumnMask (h9216 11), ColumnLegal s t →
      potential9216 11 t ≤ potential9216 10 s + maskCost t := by
  simp only [potential9216,numPotential9216,h9216,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step9216_10
private theorem step9216_11 : ∀ s : ColumnMask (h9216 11),
    ∀ t : ColumnMask (h9216 12), ColumnLegal s t →
      potential9216 12 t ≤ potential9216 11 s + maskCost t := by
  simp only [potential9216,numPotential9216,h9216,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step9216_11
private theorem step9216_12 : ∀ s : ColumnMask (h9216 12),
    ∀ t : ColumnMask (h9216 13), ColumnLegal s t →
      potential9216 13 t ≤ potential9216 12 s + maskCost t := by
  simp only [potential9216,numPotential9216,h9216,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step9216_12

private theorem steps9216 : ∀ a : Fin 13, ∀ s : ColumnMask (h9216 a.val),
    ∀ t : ColumnMask (h9216 (a.val+1)), ColumnLegal s t →
      potential9216 (a.val+1) t ≤ potential9216 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step9216_0
  · exact step9216_1
  · exact step9216_2
  · exact step9216_3
  · exact step9216_4
  · exact step9216_5
  · exact step9216_6
  · exact step9216_7
  · exact step9216_8
  · exact step9216_9
  · exact step9216_10
  · exact step9216_11
  · exact step9216_12

private theorem terminal9216 : ∀ s : ColumnMask (h9216 13),
    22 ≤ potential9216 13 s := by
  simp only [potential9216,numPotential9216,h9216,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_9216 : G1At 9216 := by
  have hh : ∀ a : Fin 14, h9216 a.val = colSize 9216 a.val := by decide
  have hg : g 9216 = 22 := by decide
  have cert : ColumnLowerCertificate 14 h9216 22 :=
    { potential := potential9216
      initial := initial9216
      step := by
        intro a ha s t hl
        exact steps9216 ⟨a,by omega⟩ s t hl
      terminal := terminal9216 }
  apply certificate_g1 (height := h9216) (w := 14) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_9216
end Erdos168G1.BaseCases
