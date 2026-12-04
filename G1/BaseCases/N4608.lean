import G1.BaseData.N4608
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial4608 : ∀ s : ColumnMask (h4608 0),
    potential4608 0 s ≤ maskCost s := by
  simp only [potential4608,numPotential4608,h4608,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial4608
private theorem step4608_0 : ∀ s : ColumnMask (h4608 0),
    ∀ t : ColumnMask (h4608 1), ColumnLegal s t →
      potential4608 1 t ≤ potential4608 0 s + maskCost t := by
  simp only [potential4608,numPotential4608,h4608,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4608_0
private theorem step4608_1 : ∀ s : ColumnMask (h4608 1),
    ∀ t : ColumnMask (h4608 2), ColumnLegal s t →
      potential4608 2 t ≤ potential4608 1 s + maskCost t := by
  simp only [potential4608,numPotential4608,h4608,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4608_1
private theorem step4608_2 : ∀ s : ColumnMask (h4608 2),
    ∀ t : ColumnMask (h4608 3), ColumnLegal s t →
      potential4608 3 t ≤ potential4608 2 s + maskCost t := by
  simp only [potential4608,numPotential4608,h4608,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4608_2
private theorem step4608_3 : ∀ s : ColumnMask (h4608 3),
    ∀ t : ColumnMask (h4608 4), ColumnLegal s t →
      potential4608 4 t ≤ potential4608 3 s + maskCost t := by
  simp only [potential4608,numPotential4608,h4608,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4608_3
private theorem step4608_4 : ∀ s : ColumnMask (h4608 4),
    ∀ t : ColumnMask (h4608 5), ColumnLegal s t →
      potential4608 5 t ≤ potential4608 4 s + maskCost t := by
  simp only [potential4608,numPotential4608,h4608,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4608_4
private theorem step4608_5 : ∀ s : ColumnMask (h4608 5),
    ∀ t : ColumnMask (h4608 6), ColumnLegal s t →
      potential4608 6 t ≤ potential4608 5 s + maskCost t := by
  simp only [potential4608,numPotential4608,h4608,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4608_5
private theorem step4608_6 : ∀ s : ColumnMask (h4608 6),
    ∀ t : ColumnMask (h4608 7), ColumnLegal s t →
      potential4608 7 t ≤ potential4608 6 s + maskCost t := by
  simp only [potential4608,numPotential4608,h4608,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4608_6
private theorem step4608_7 : ∀ s : ColumnMask (h4608 7),
    ∀ t : ColumnMask (h4608 8), ColumnLegal s t →
      potential4608 8 t ≤ potential4608 7 s + maskCost t := by
  simp only [potential4608,numPotential4608,h4608,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4608_7
private theorem step4608_8 : ∀ s : ColumnMask (h4608 8),
    ∀ t : ColumnMask (h4608 9), ColumnLegal s t →
      potential4608 9 t ≤ potential4608 8 s + maskCost t := by
  simp only [potential4608,numPotential4608,h4608,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4608_8
private theorem step4608_9 : ∀ s : ColumnMask (h4608 9),
    ∀ t : ColumnMask (h4608 10), ColumnLegal s t →
      potential4608 10 t ≤ potential4608 9 s + maskCost t := by
  simp only [potential4608,numPotential4608,h4608,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4608_9
private theorem step4608_10 : ∀ s : ColumnMask (h4608 10),
    ∀ t : ColumnMask (h4608 11), ColumnLegal s t →
      potential4608 11 t ≤ potential4608 10 s + maskCost t := by
  simp only [potential4608,numPotential4608,h4608,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4608_10
private theorem step4608_11 : ∀ s : ColumnMask (h4608 11),
    ∀ t : ColumnMask (h4608 12), ColumnLegal s t →
      potential4608 12 t ≤ potential4608 11 s + maskCost t := by
  simp only [potential4608,numPotential4608,h4608,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4608_11

private theorem steps4608 : ∀ a : Fin 12, ∀ s : ColumnMask (h4608 a.val),
    ∀ t : ColumnMask (h4608 (a.val+1)), ColumnLegal s t →
      potential4608 (a.val+1) t ≤ potential4608 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step4608_0
  · exact step4608_1
  · exact step4608_2
  · exact step4608_3
  · exact step4608_4
  · exact step4608_5
  · exact step4608_6
  · exact step4608_7
  · exact step4608_8
  · exact step4608_9
  · exact step4608_10
  · exact step4608_11

private theorem terminal4608 : ∀ s : ColumnMask (h4608 12),
    19 ≤ potential4608 12 s := by
  simp only [potential4608,numPotential4608,h4608,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_4608 : G1At 4608 := by
  have hh : ∀ a : Fin 13, h4608 a.val = colSize 4608 a.val := by decide
  have hg : g 4608 = 19 := by decide
  have cert : ColumnLowerCertificate 13 h4608 19 :=
    { potential := potential4608
      initial := initial4608
      step := by
        intro a ha s t hl
        exact steps4608 ⟨a,by omega⟩ s t hl
      terminal := terminal4608 }
  apply certificate_g1 (height := h4608) (w := 13) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_4608
end Erdos168G1.BaseCases
