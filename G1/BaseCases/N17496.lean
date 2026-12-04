import G1.BaseData.N17496
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial17496 : ∀ s : ColumnMask (h17496 0),
    potential17496 0 s ≤ maskCost s := by
  simp only [potential17496,numPotential17496,h17496,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial17496
private theorem step17496_0 : ∀ s : ColumnMask (h17496 0),
    ∀ t : ColumnMask (h17496 1), ColumnLegal s t →
      potential17496 1 t ≤ potential17496 0 s + maskCost t := by
  simp only [potential17496,numPotential17496,h17496,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step17496_0
private theorem step17496_1 : ∀ s : ColumnMask (h17496 1),
    ∀ t : ColumnMask (h17496 2), ColumnLegal s t →
      potential17496 2 t ≤ potential17496 1 s + maskCost t := by
  simp only [potential17496,numPotential17496,h17496,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step17496_1
private theorem step17496_2 : ∀ s : ColumnMask (h17496 2),
    ∀ t : ColumnMask (h17496 3), ColumnLegal s t →
      potential17496 3 t ≤ potential17496 2 s + maskCost t := by
  simp only [potential17496,numPotential17496,h17496,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step17496_2
private theorem step17496_3 : ∀ s : ColumnMask (h17496 3),
    ∀ t : ColumnMask (h17496 4), ColumnLegal s t →
      potential17496 4 t ≤ potential17496 3 s + maskCost t := by
  simp only [potential17496,numPotential17496,h17496,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step17496_3
private theorem step17496_4 : ∀ s : ColumnMask (h17496 4),
    ∀ t : ColumnMask (h17496 5), ColumnLegal s t →
      potential17496 5 t ≤ potential17496 4 s + maskCost t := by
  simp only [potential17496,numPotential17496,h17496,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step17496_4
private theorem step17496_5 : ∀ s : ColumnMask (h17496 5),
    ∀ t : ColumnMask (h17496 6), ColumnLegal s t →
      potential17496 6 t ≤ potential17496 5 s + maskCost t := by
  simp only [potential17496,numPotential17496,h17496,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step17496_5
private theorem step17496_6 : ∀ s : ColumnMask (h17496 6),
    ∀ t : ColumnMask (h17496 7), ColumnLegal s t →
      potential17496 7 t ≤ potential17496 6 s + maskCost t := by
  simp only [potential17496,numPotential17496,h17496,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step17496_6
private theorem step17496_7 : ∀ s : ColumnMask (h17496 7),
    ∀ t : ColumnMask (h17496 8), ColumnLegal s t →
      potential17496 8 t ≤ potential17496 7 s + maskCost t := by
  simp only [potential17496,numPotential17496,h17496,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step17496_7
private theorem step17496_8 : ∀ s : ColumnMask (h17496 8),
    ∀ t : ColumnMask (h17496 9), ColumnLegal s t →
      potential17496 9 t ≤ potential17496 8 s + maskCost t := by
  simp only [potential17496,numPotential17496,h17496,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step17496_8
private theorem step17496_9 : ∀ s : ColumnMask (h17496 9),
    ∀ t : ColumnMask (h17496 10), ColumnLegal s t →
      potential17496 10 t ≤ potential17496 9 s + maskCost t := by
  simp only [potential17496,numPotential17496,h17496,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step17496_9
private theorem step17496_10 : ∀ s : ColumnMask (h17496 10),
    ∀ t : ColumnMask (h17496 11), ColumnLegal s t →
      potential17496 11 t ≤ potential17496 10 s + maskCost t := by
  simp only [potential17496,numPotential17496,h17496,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step17496_10
private theorem step17496_11 : ∀ s : ColumnMask (h17496 11),
    ∀ t : ColumnMask (h17496 12), ColumnLegal s t →
      potential17496 12 t ≤ potential17496 11 s + maskCost t := by
  simp only [potential17496,numPotential17496,h17496,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step17496_11
private theorem step17496_12 : ∀ s : ColumnMask (h17496 12),
    ∀ t : ColumnMask (h17496 13), ColumnLegal s t →
      potential17496 13 t ≤ potential17496 12 s + maskCost t := by
  simp only [potential17496,numPotential17496,h17496,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step17496_12
private theorem step17496_13 : ∀ s : ColumnMask (h17496 13),
    ∀ t : ColumnMask (h17496 14), ColumnLegal s t →
      potential17496 14 t ≤ potential17496 13 s + maskCost t := by
  simp only [potential17496,numPotential17496,h17496,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step17496_13

private theorem steps17496 : ∀ a : Fin 14, ∀ s : ColumnMask (h17496 a.val),
    ∀ t : ColumnMask (h17496 (a.val+1)), ColumnLegal s t →
      potential17496 (a.val+1) t ≤ potential17496 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step17496_0
  · exact step17496_1
  · exact step17496_2
  · exact step17496_3
  · exact step17496_4
  · exact step17496_5
  · exact step17496_6
  · exact step17496_7
  · exact step17496_8
  · exact step17496_9
  · exact step17496_10
  · exact step17496_11
  · exact step17496_12
  · exact step17496_13

private theorem terminal17496 : ∀ s : ColumnMask (h17496 14),
    24 ≤ potential17496 14 s := by
  simp only [potential17496,numPotential17496,h17496,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_17496 : G1At 17496 := by
  have hh : ∀ a : Fin 15, h17496 a.val = colSize 17496 a.val := by decide
  have hg : g 17496 = 24 := by decide
  have cert : ColumnLowerCertificate 15 h17496 24 :=
    { potential := potential17496
      initial := initial17496
      step := by
        intro a ha s t hl
        exact steps17496 ⟨a,by omega⟩ s t hl
      terminal := terminal17496 }
  apply certificate_g1 (height := h17496) (w := 15) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_17496
end Erdos168G1.BaseCases
