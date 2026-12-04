import G1.BaseData.N4096
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial4096 : ∀ s : ColumnMask (h4096 0),
    potential4096 0 s ≤ maskCost s := by
  simp only [potential4096,numPotential4096,h4096,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial4096
private theorem step4096_0 : ∀ s : ColumnMask (h4096 0),
    ∀ t : ColumnMask (h4096 1), ColumnLegal s t →
      potential4096 1 t ≤ potential4096 0 s + maskCost t := by
  simp only [potential4096,numPotential4096,h4096,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4096_0
private theorem step4096_1 : ∀ s : ColumnMask (h4096 1),
    ∀ t : ColumnMask (h4096 2), ColumnLegal s t →
      potential4096 2 t ≤ potential4096 1 s + maskCost t := by
  simp only [potential4096,numPotential4096,h4096,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4096_1
private theorem step4096_2 : ∀ s : ColumnMask (h4096 2),
    ∀ t : ColumnMask (h4096 3), ColumnLegal s t →
      potential4096 3 t ≤ potential4096 2 s + maskCost t := by
  simp only [potential4096,numPotential4096,h4096,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4096_2
private theorem step4096_3 : ∀ s : ColumnMask (h4096 3),
    ∀ t : ColumnMask (h4096 4), ColumnLegal s t →
      potential4096 4 t ≤ potential4096 3 s + maskCost t := by
  simp only [potential4096,numPotential4096,h4096,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4096_3
private theorem step4096_4 : ∀ s : ColumnMask (h4096 4),
    ∀ t : ColumnMask (h4096 5), ColumnLegal s t →
      potential4096 5 t ≤ potential4096 4 s + maskCost t := by
  simp only [potential4096,numPotential4096,h4096,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4096_4
private theorem step4096_5 : ∀ s : ColumnMask (h4096 5),
    ∀ t : ColumnMask (h4096 6), ColumnLegal s t →
      potential4096 6 t ≤ potential4096 5 s + maskCost t := by
  simp only [potential4096,numPotential4096,h4096,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4096_5
private theorem step4096_6 : ∀ s : ColumnMask (h4096 6),
    ∀ t : ColumnMask (h4096 7), ColumnLegal s t →
      potential4096 7 t ≤ potential4096 6 s + maskCost t := by
  simp only [potential4096,numPotential4096,h4096,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4096_6
private theorem step4096_7 : ∀ s : ColumnMask (h4096 7),
    ∀ t : ColumnMask (h4096 8), ColumnLegal s t →
      potential4096 8 t ≤ potential4096 7 s + maskCost t := by
  simp only [potential4096,numPotential4096,h4096,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4096_7
private theorem step4096_8 : ∀ s : ColumnMask (h4096 8),
    ∀ t : ColumnMask (h4096 9), ColumnLegal s t →
      potential4096 9 t ≤ potential4096 8 s + maskCost t := by
  simp only [potential4096,numPotential4096,h4096,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4096_8
private theorem step4096_9 : ∀ s : ColumnMask (h4096 9),
    ∀ t : ColumnMask (h4096 10), ColumnLegal s t →
      potential4096 10 t ≤ potential4096 9 s + maskCost t := by
  simp only [potential4096,numPotential4096,h4096,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4096_9
private theorem step4096_10 : ∀ s : ColumnMask (h4096 10),
    ∀ t : ColumnMask (h4096 11), ColumnLegal s t →
      potential4096 11 t ≤ potential4096 10 s + maskCost t := by
  simp only [potential4096,numPotential4096,h4096,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4096_10
private theorem step4096_11 : ∀ s : ColumnMask (h4096 11),
    ∀ t : ColumnMask (h4096 12), ColumnLegal s t →
      potential4096 12 t ≤ potential4096 11 s + maskCost t := by
  simp only [potential4096,numPotential4096,h4096,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4096_11

private theorem steps4096 : ∀ a : Fin 12, ∀ s : ColumnMask (h4096 a.val),
    ∀ t : ColumnMask (h4096 (a.val+1)), ColumnLegal s t →
      potential4096 (a.val+1) t ≤ potential4096 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step4096_0
  · exact step4096_1
  · exact step4096_2
  · exact step4096_3
  · exact step4096_4
  · exact step4096_5
  · exact step4096_6
  · exact step4096_7
  · exact step4096_8
  · exact step4096_9
  · exact step4096_10
  · exact step4096_11

private theorem terminal4096 : ∀ s : ColumnMask (h4096 12),
    18 ≤ potential4096 12 s := by
  simp only [potential4096,numPotential4096,h4096,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_4096 : G1At 4096 := by
  have hh : ∀ a : Fin 13, h4096 a.val = colSize 4096 a.val := by decide
  have hg : g 4096 = 18 := by decide
  have cert : ColumnLowerCertificate 13 h4096 18 :=
    { potential := potential4096
      initial := initial4096
      step := by
        intro a ha s t hl
        exact steps4096 ⟨a,by omega⟩ s t hl
      terminal := terminal4096 }
  apply certificate_g1 (height := h4096) (w := 13) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_4096
end Erdos168G1.BaseCases
