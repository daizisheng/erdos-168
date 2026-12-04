import G1.BaseData.N10368
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial10368 : ∀ s : ColumnMask (h10368 0),
    potential10368 0 s ≤ maskCost s := by
  simp only [potential10368,numPotential10368,h10368,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial10368
private theorem step10368_0 : ∀ s : ColumnMask (h10368 0),
    ∀ t : ColumnMask (h10368 1), ColumnLegal s t →
      potential10368 1 t ≤ potential10368 0 s + maskCost t := by
  simp only [potential10368,numPotential10368,h10368,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step10368_0
private theorem step10368_1 : ∀ s : ColumnMask (h10368 1),
    ∀ t : ColumnMask (h10368 2), ColumnLegal s t →
      potential10368 2 t ≤ potential10368 1 s + maskCost t := by
  simp only [potential10368,numPotential10368,h10368,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step10368_1
private theorem step10368_2 : ∀ s : ColumnMask (h10368 2),
    ∀ t : ColumnMask (h10368 3), ColumnLegal s t →
      potential10368 3 t ≤ potential10368 2 s + maskCost t := by
  simp only [potential10368,numPotential10368,h10368,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step10368_2
private theorem step10368_3 : ∀ s : ColumnMask (h10368 3),
    ∀ t : ColumnMask (h10368 4), ColumnLegal s t →
      potential10368 4 t ≤ potential10368 3 s + maskCost t := by
  simp only [potential10368,numPotential10368,h10368,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step10368_3
private theorem step10368_4 : ∀ s : ColumnMask (h10368 4),
    ∀ t : ColumnMask (h10368 5), ColumnLegal s t →
      potential10368 5 t ≤ potential10368 4 s + maskCost t := by
  simp only [potential10368,numPotential10368,h10368,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step10368_4
private theorem step10368_5 : ∀ s : ColumnMask (h10368 5),
    ∀ t : ColumnMask (h10368 6), ColumnLegal s t →
      potential10368 6 t ≤ potential10368 5 s + maskCost t := by
  simp only [potential10368,numPotential10368,h10368,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step10368_5
private theorem step10368_6 : ∀ s : ColumnMask (h10368 6),
    ∀ t : ColumnMask (h10368 7), ColumnLegal s t →
      potential10368 7 t ≤ potential10368 6 s + maskCost t := by
  simp only [potential10368,numPotential10368,h10368,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step10368_6
private theorem step10368_7 : ∀ s : ColumnMask (h10368 7),
    ∀ t : ColumnMask (h10368 8), ColumnLegal s t →
      potential10368 8 t ≤ potential10368 7 s + maskCost t := by
  simp only [potential10368,numPotential10368,h10368,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step10368_7
private theorem step10368_8 : ∀ s : ColumnMask (h10368 8),
    ∀ t : ColumnMask (h10368 9), ColumnLegal s t →
      potential10368 9 t ≤ potential10368 8 s + maskCost t := by
  simp only [potential10368,numPotential10368,h10368,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step10368_8
private theorem step10368_9 : ∀ s : ColumnMask (h10368 9),
    ∀ t : ColumnMask (h10368 10), ColumnLegal s t →
      potential10368 10 t ≤ potential10368 9 s + maskCost t := by
  simp only [potential10368,numPotential10368,h10368,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step10368_9
private theorem step10368_10 : ∀ s : ColumnMask (h10368 10),
    ∀ t : ColumnMask (h10368 11), ColumnLegal s t →
      potential10368 11 t ≤ potential10368 10 s + maskCost t := by
  simp only [potential10368,numPotential10368,h10368,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step10368_10
private theorem step10368_11 : ∀ s : ColumnMask (h10368 11),
    ∀ t : ColumnMask (h10368 12), ColumnLegal s t →
      potential10368 12 t ≤ potential10368 11 s + maskCost t := by
  simp only [potential10368,numPotential10368,h10368,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step10368_11
private theorem step10368_12 : ∀ s : ColumnMask (h10368 12),
    ∀ t : ColumnMask (h10368 13), ColumnLegal s t →
      potential10368 13 t ≤ potential10368 12 s + maskCost t := by
  simp only [potential10368,numPotential10368,h10368,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step10368_12

private theorem steps10368 : ∀ a : Fin 13, ∀ s : ColumnMask (h10368 a.val),
    ∀ t : ColumnMask (h10368 (a.val+1)), ColumnLegal s t →
      potential10368 (a.val+1) t ≤ potential10368 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step10368_0
  · exact step10368_1
  · exact step10368_2
  · exact step10368_3
  · exact step10368_4
  · exact step10368_5
  · exact step10368_6
  · exact step10368_7
  · exact step10368_8
  · exact step10368_9
  · exact step10368_10
  · exact step10368_11
  · exact step10368_12

private theorem terminal10368 : ∀ s : ColumnMask (h10368 13),
    22 ≤ potential10368 13 s := by
  simp only [potential10368,numPotential10368,h10368,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_10368 : G1At 10368 := by
  have hh : ∀ a : Fin 14, h10368 a.val = colSize 10368 a.val := by decide
  have hg : g 10368 = 22 := by decide
  have cert : ColumnLowerCertificate 14 h10368 22 :=
    { potential := potential10368
      initial := initial10368
      step := by
        intro a ha s t hl
        exact steps10368 ⟨a,by omega⟩ s t hl
      terminal := terminal10368 }
  apply certificate_g1 (height := h10368) (w := 14) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_10368
end Erdos168G1.BaseCases
