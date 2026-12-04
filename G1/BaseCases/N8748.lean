import G1.BaseData.N8748
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial8748 : ∀ s : ColumnMask (h8748 0),
    potential8748 0 s ≤ maskCost s := by
  simp only [potential8748,numPotential8748,h8748,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial8748
private theorem step8748_0 : ∀ s : ColumnMask (h8748 0),
    ∀ t : ColumnMask (h8748 1), ColumnLegal s t →
      potential8748 1 t ≤ potential8748 0 s + maskCost t := by
  simp only [potential8748,numPotential8748,h8748,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8748_0
private theorem step8748_1 : ∀ s : ColumnMask (h8748 1),
    ∀ t : ColumnMask (h8748 2), ColumnLegal s t →
      potential8748 2 t ≤ potential8748 1 s + maskCost t := by
  simp only [potential8748,numPotential8748,h8748,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8748_1
private theorem step8748_2 : ∀ s : ColumnMask (h8748 2),
    ∀ t : ColumnMask (h8748 3), ColumnLegal s t →
      potential8748 3 t ≤ potential8748 2 s + maskCost t := by
  simp only [potential8748,numPotential8748,h8748,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8748_2
private theorem step8748_3 : ∀ s : ColumnMask (h8748 3),
    ∀ t : ColumnMask (h8748 4), ColumnLegal s t →
      potential8748 4 t ≤ potential8748 3 s + maskCost t := by
  simp only [potential8748,numPotential8748,h8748,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8748_3
private theorem step8748_4 : ∀ s : ColumnMask (h8748 4),
    ∀ t : ColumnMask (h8748 5), ColumnLegal s t →
      potential8748 5 t ≤ potential8748 4 s + maskCost t := by
  simp only [potential8748,numPotential8748,h8748,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8748_4
private theorem step8748_5 : ∀ s : ColumnMask (h8748 5),
    ∀ t : ColumnMask (h8748 6), ColumnLegal s t →
      potential8748 6 t ≤ potential8748 5 s + maskCost t := by
  simp only [potential8748,numPotential8748,h8748,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8748_5
private theorem step8748_6 : ∀ s : ColumnMask (h8748 6),
    ∀ t : ColumnMask (h8748 7), ColumnLegal s t →
      potential8748 7 t ≤ potential8748 6 s + maskCost t := by
  simp only [potential8748,numPotential8748,h8748,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8748_6
private theorem step8748_7 : ∀ s : ColumnMask (h8748 7),
    ∀ t : ColumnMask (h8748 8), ColumnLegal s t →
      potential8748 8 t ≤ potential8748 7 s + maskCost t := by
  simp only [potential8748,numPotential8748,h8748,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8748_7
private theorem step8748_8 : ∀ s : ColumnMask (h8748 8),
    ∀ t : ColumnMask (h8748 9), ColumnLegal s t →
      potential8748 9 t ≤ potential8748 8 s + maskCost t := by
  simp only [potential8748,numPotential8748,h8748,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8748_8
private theorem step8748_9 : ∀ s : ColumnMask (h8748 9),
    ∀ t : ColumnMask (h8748 10), ColumnLegal s t →
      potential8748 10 t ≤ potential8748 9 s + maskCost t := by
  simp only [potential8748,numPotential8748,h8748,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8748_9
private theorem step8748_10 : ∀ s : ColumnMask (h8748 10),
    ∀ t : ColumnMask (h8748 11), ColumnLegal s t →
      potential8748 11 t ≤ potential8748 10 s + maskCost t := by
  simp only [potential8748,numPotential8748,h8748,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8748_10
private theorem step8748_11 : ∀ s : ColumnMask (h8748 11),
    ∀ t : ColumnMask (h8748 12), ColumnLegal s t →
      potential8748 12 t ≤ potential8748 11 s + maskCost t := by
  simp only [potential8748,numPotential8748,h8748,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8748_11
private theorem step8748_12 : ∀ s : ColumnMask (h8748 12),
    ∀ t : ColumnMask (h8748 13), ColumnLegal s t →
      potential8748 13 t ≤ potential8748 12 s + maskCost t := by
  simp only [potential8748,numPotential8748,h8748,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step8748_12

private theorem steps8748 : ∀ a : Fin 13, ∀ s : ColumnMask (h8748 a.val),
    ∀ t : ColumnMask (h8748 (a.val+1)), ColumnLegal s t →
      potential8748 (a.val+1) t ≤ potential8748 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step8748_0
  · exact step8748_1
  · exact step8748_2
  · exact step8748_3
  · exact step8748_4
  · exact step8748_5
  · exact step8748_6
  · exact step8748_7
  · exact step8748_8
  · exact step8748_9
  · exact step8748_10
  · exact step8748_11
  · exact step8748_12

private theorem terminal8748 : ∀ s : ColumnMask (h8748 13),
    21 ≤ potential8748 13 s := by
  simp only [potential8748,numPotential8748,h8748,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_8748 : G1At 8748 := by
  have hh : ∀ a : Fin 14, h8748 a.val = colSize 8748 a.val := by decide
  have hg : g 8748 = 21 := by decide
  have cert : ColumnLowerCertificate 14 h8748 21 :=
    { potential := potential8748
      initial := initial8748
      step := by
        intro a ha s t hl
        exact steps8748 ⟨a,by omega⟩ s t hl
      terminal := terminal8748 }
  apply certificate_g1 (height := h8748) (w := 14) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_8748
end Erdos168G1.BaseCases
