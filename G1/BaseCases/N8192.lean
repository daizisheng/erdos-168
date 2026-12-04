import G1.BaseData.N8192
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial8192 : ∀ s : ColumnMask (h8192 0),
    potential8192 0 s ≤ maskCost s := by
  simp only [potential8192,numPotential8192,h8192,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial8192
private theorem step8192_0 : ∀ s : ColumnMask (h8192 0),
    ∀ t : ColumnMask (h8192 1), ColumnLegal s t →
      potential8192 1 t ≤ potential8192 0 s + maskCost t := by
  simp only [potential8192,numPotential8192,h8192,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8192_0
private theorem step8192_1 : ∀ s : ColumnMask (h8192 1),
    ∀ t : ColumnMask (h8192 2), ColumnLegal s t →
      potential8192 2 t ≤ potential8192 1 s + maskCost t := by
  simp only [potential8192,numPotential8192,h8192,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8192_1
private theorem step8192_2 : ∀ s : ColumnMask (h8192 2),
    ∀ t : ColumnMask (h8192 3), ColumnLegal s t →
      potential8192 3 t ≤ potential8192 2 s + maskCost t := by
  simp only [potential8192,numPotential8192,h8192,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8192_2
private theorem step8192_3 : ∀ s : ColumnMask (h8192 3),
    ∀ t : ColumnMask (h8192 4), ColumnLegal s t →
      potential8192 4 t ≤ potential8192 3 s + maskCost t := by
  simp only [potential8192,numPotential8192,h8192,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8192_3
private theorem step8192_4 : ∀ s : ColumnMask (h8192 4),
    ∀ t : ColumnMask (h8192 5), ColumnLegal s t →
      potential8192 5 t ≤ potential8192 4 s + maskCost t := by
  simp only [potential8192,numPotential8192,h8192,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8192_4
private theorem step8192_5 : ∀ s : ColumnMask (h8192 5),
    ∀ t : ColumnMask (h8192 6), ColumnLegal s t →
      potential8192 6 t ≤ potential8192 5 s + maskCost t := by
  simp only [potential8192,numPotential8192,h8192,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8192_5
private theorem step8192_6 : ∀ s : ColumnMask (h8192 6),
    ∀ t : ColumnMask (h8192 7), ColumnLegal s t →
      potential8192 7 t ≤ potential8192 6 s + maskCost t := by
  simp only [potential8192,numPotential8192,h8192,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8192_6
private theorem step8192_7 : ∀ s : ColumnMask (h8192 7),
    ∀ t : ColumnMask (h8192 8), ColumnLegal s t →
      potential8192 8 t ≤ potential8192 7 s + maskCost t := by
  simp only [potential8192,numPotential8192,h8192,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8192_7
private theorem step8192_8 : ∀ s : ColumnMask (h8192 8),
    ∀ t : ColumnMask (h8192 9), ColumnLegal s t →
      potential8192 9 t ≤ potential8192 8 s + maskCost t := by
  simp only [potential8192,numPotential8192,h8192,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8192_8
private theorem step8192_9 : ∀ s : ColumnMask (h8192 9),
    ∀ t : ColumnMask (h8192 10), ColumnLegal s t →
      potential8192 10 t ≤ potential8192 9 s + maskCost t := by
  simp only [potential8192,numPotential8192,h8192,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8192_9
private theorem step8192_10 : ∀ s : ColumnMask (h8192 10),
    ∀ t : ColumnMask (h8192 11), ColumnLegal s t →
      potential8192 11 t ≤ potential8192 10 s + maskCost t := by
  simp only [potential8192,numPotential8192,h8192,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8192_10
private theorem step8192_11 : ∀ s : ColumnMask (h8192 11),
    ∀ t : ColumnMask (h8192 12), ColumnLegal s t →
      potential8192 12 t ≤ potential8192 11 s + maskCost t := by
  simp only [potential8192,numPotential8192,h8192,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8192_11
private theorem step8192_12 : ∀ s : ColumnMask (h8192 12),
    ∀ t : ColumnMask (h8192 13), ColumnLegal s t →
      potential8192 13 t ≤ potential8192 12 s + maskCost t := by
  simp only [potential8192,numPotential8192,h8192,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8192_12

private theorem steps8192 : ∀ a : Fin 13, ∀ s : ColumnMask (h8192 a.val),
    ∀ t : ColumnMask (h8192 (a.val+1)), ColumnLegal s t →
      potential8192 (a.val+1) t ≤ potential8192 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step8192_0
  · exact step8192_1
  · exact step8192_2
  · exact step8192_3
  · exact step8192_4
  · exact step8192_5
  · exact step8192_6
  · exact step8192_7
  · exact step8192_8
  · exact step8192_9
  · exact step8192_10
  · exact step8192_11
  · exact step8192_12

private theorem terminal8192 : ∀ s : ColumnMask (h8192 13),
    21 ≤ potential8192 13 s := by
  simp only [potential8192,numPotential8192,h8192,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_8192 : G1At 8192 := by
  have hh : ∀ a : Fin 14, h8192 a.val = colSize 8192 a.val := by decide
  have hg : g 8192 = 21 := by decide
  have cert : ColumnLowerCertificate 14 h8192 21 :=
    { potential := potential8192
      initial := initial8192
      step := by
        intro a ha s t hl
        exact steps8192 ⟨a,by omega⟩ s t hl
      terminal := terminal8192 }
  apply certificate_g1 (height := h8192) (w := 14) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_8192
end Erdos168G1.BaseCases
