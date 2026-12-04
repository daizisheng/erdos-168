import G1.BaseData.N49152
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial49152 : ∀ s : ColumnMask (h49152 0),
    potential49152 0 s ≤ maskCost s := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial49152
private theorem step49152_0 : ∀ s : ColumnMask (h49152 0),
    ∀ t : ColumnMask (h49152 1), ColumnLegal s t →
      potential49152 1 t ≤ potential49152 0 s + maskCost t := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step49152_0
private theorem step49152_1 : ∀ s : ColumnMask (h49152 1),
    ∀ t : ColumnMask (h49152 2), ColumnLegal s t →
      potential49152 2 t ≤ potential49152 1 s + maskCost t := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step49152_1
private theorem step49152_2 : ∀ s : ColumnMask (h49152 2),
    ∀ t : ColumnMask (h49152 3), ColumnLegal s t →
      potential49152 3 t ≤ potential49152 2 s + maskCost t := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step49152_2
private theorem step49152_3 : ∀ s : ColumnMask (h49152 3),
    ∀ t : ColumnMask (h49152 4), ColumnLegal s t →
      potential49152 4 t ≤ potential49152 3 s + maskCost t := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step49152_3
private theorem step49152_4 : ∀ s : ColumnMask (h49152 4),
    ∀ t : ColumnMask (h49152 5), ColumnLegal s t →
      potential49152 5 t ≤ potential49152 4 s + maskCost t := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step49152_4
private theorem step49152_5 : ∀ s : ColumnMask (h49152 5),
    ∀ t : ColumnMask (h49152 6), ColumnLegal s t →
      potential49152 6 t ≤ potential49152 5 s + maskCost t := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step49152_5
private theorem step49152_6 : ∀ s : ColumnMask (h49152 6),
    ∀ t : ColumnMask (h49152 7), ColumnLegal s t →
      potential49152 7 t ≤ potential49152 6 s + maskCost t := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step49152_6
private theorem step49152_7 : ∀ s : ColumnMask (h49152 7),
    ∀ t : ColumnMask (h49152 8), ColumnLegal s t →
      potential49152 8 t ≤ potential49152 7 s + maskCost t := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step49152_7
private theorem step49152_8 : ∀ s : ColumnMask (h49152 8),
    ∀ t : ColumnMask (h49152 9), ColumnLegal s t →
      potential49152 9 t ≤ potential49152 8 s + maskCost t := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step49152_8
private theorem step49152_9 : ∀ s : ColumnMask (h49152 9),
    ∀ t : ColumnMask (h49152 10), ColumnLegal s t →
      potential49152 10 t ≤ potential49152 9 s + maskCost t := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step49152_9
private theorem step49152_10 : ∀ s : ColumnMask (h49152 10),
    ∀ t : ColumnMask (h49152 11), ColumnLegal s t →
      potential49152 11 t ≤ potential49152 10 s + maskCost t := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step49152_10
private theorem step49152_11 : ∀ s : ColumnMask (h49152 11),
    ∀ t : ColumnMask (h49152 12), ColumnLegal s t →
      potential49152 12 t ≤ potential49152 11 s + maskCost t := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step49152_11
private theorem step49152_12 : ∀ s : ColumnMask (h49152 12),
    ∀ t : ColumnMask (h49152 13), ColumnLegal s t →
      potential49152 13 t ≤ potential49152 12 s + maskCost t := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step49152_12
private theorem step49152_13 : ∀ s : ColumnMask (h49152 13),
    ∀ t : ColumnMask (h49152 14), ColumnLegal s t →
      potential49152 14 t ≤ potential49152 13 s + maskCost t := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step49152_13
private theorem step49152_14 : ∀ s : ColumnMask (h49152 14),
    ∀ t : ColumnMask (h49152 15), ColumnLegal s t →
      potential49152 15 t ≤ potential49152 14 s + maskCost t := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step49152_14

private theorem steps49152 : ∀ a : Fin 15, ∀ s : ColumnMask (h49152 a.val),
    ∀ t : ColumnMask (h49152 (a.val+1)), ColumnLegal s t →
      potential49152 (a.val+1) t ≤ potential49152 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step49152_0
  · exact step49152_1
  · exact step49152_2
  · exact step49152_3
  · exact step49152_4
  · exact step49152_5
  · exact step49152_6
  · exact step49152_7
  · exact step49152_8
  · exact step49152_9
  · exact step49152_10
  · exact step49152_11
  · exact step49152_12
  · exact step49152_13
  · exact step49152_14

private theorem terminal49152 : ∀ s : ColumnMask (h49152 15),
    29 ≤ potential49152 15 s := by
  simp only [potential49152,numPotential49152,h49152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_49152 : G1At 49152 := by
  have hh : ∀ a : Fin 16, h49152 a.val = colSize 49152 a.val := by decide
  have hg : g 49152 = 29 := by decide
  have cert : ColumnLowerCertificate 16 h49152 29 :=
    { potential := potential49152
      initial := initial49152
      step := by
        intro a ha s t hl
        exact steps49152 ⟨a,by omega⟩ s t hl
      terminal := terminal49152 }
  apply certificate_g1 (height := h49152) (w := 16) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_49152
end Erdos168G1.BaseCases
