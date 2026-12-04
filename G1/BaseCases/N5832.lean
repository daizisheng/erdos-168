import G1.BaseData.N5832
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial5832 : ∀ s : ColumnMask (h5832 0),
    potential5832 0 s ≤ maskCost s := by
  simp only [potential5832,numPotential5832,h5832,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial5832
private theorem step5832_0 : ∀ s : ColumnMask (h5832 0),
    ∀ t : ColumnMask (h5832 1), ColumnLegal s t →
      potential5832 1 t ≤ potential5832 0 s + maskCost t := by
  simp only [potential5832,numPotential5832,h5832,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5832_0
private theorem step5832_1 : ∀ s : ColumnMask (h5832 1),
    ∀ t : ColumnMask (h5832 2), ColumnLegal s t →
      potential5832 2 t ≤ potential5832 1 s + maskCost t := by
  simp only [potential5832,numPotential5832,h5832,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5832_1
private theorem step5832_2 : ∀ s : ColumnMask (h5832 2),
    ∀ t : ColumnMask (h5832 3), ColumnLegal s t →
      potential5832 3 t ≤ potential5832 2 s + maskCost t := by
  simp only [potential5832,numPotential5832,h5832,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5832_2
private theorem step5832_3 : ∀ s : ColumnMask (h5832 3),
    ∀ t : ColumnMask (h5832 4), ColumnLegal s t →
      potential5832 4 t ≤ potential5832 3 s + maskCost t := by
  simp only [potential5832,numPotential5832,h5832,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5832_3
private theorem step5832_4 : ∀ s : ColumnMask (h5832 4),
    ∀ t : ColumnMask (h5832 5), ColumnLegal s t →
      potential5832 5 t ≤ potential5832 4 s + maskCost t := by
  simp only [potential5832,numPotential5832,h5832,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5832_4
private theorem step5832_5 : ∀ s : ColumnMask (h5832 5),
    ∀ t : ColumnMask (h5832 6), ColumnLegal s t →
      potential5832 6 t ≤ potential5832 5 s + maskCost t := by
  simp only [potential5832,numPotential5832,h5832,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5832_5
private theorem step5832_6 : ∀ s : ColumnMask (h5832 6),
    ∀ t : ColumnMask (h5832 7), ColumnLegal s t →
      potential5832 7 t ≤ potential5832 6 s + maskCost t := by
  simp only [potential5832,numPotential5832,h5832,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5832_6
private theorem step5832_7 : ∀ s : ColumnMask (h5832 7),
    ∀ t : ColumnMask (h5832 8), ColumnLegal s t →
      potential5832 8 t ≤ potential5832 7 s + maskCost t := by
  simp only [potential5832,numPotential5832,h5832,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5832_7
private theorem step5832_8 : ∀ s : ColumnMask (h5832 8),
    ∀ t : ColumnMask (h5832 9), ColumnLegal s t →
      potential5832 9 t ≤ potential5832 8 s + maskCost t := by
  simp only [potential5832,numPotential5832,h5832,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5832_8
private theorem step5832_9 : ∀ s : ColumnMask (h5832 9),
    ∀ t : ColumnMask (h5832 10), ColumnLegal s t →
      potential5832 10 t ≤ potential5832 9 s + maskCost t := by
  simp only [potential5832,numPotential5832,h5832,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5832_9
private theorem step5832_10 : ∀ s : ColumnMask (h5832 10),
    ∀ t : ColumnMask (h5832 11), ColumnLegal s t →
      potential5832 11 t ≤ potential5832 10 s + maskCost t := by
  simp only [potential5832,numPotential5832,h5832,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5832_10
private theorem step5832_11 : ∀ s : ColumnMask (h5832 11),
    ∀ t : ColumnMask (h5832 12), ColumnLegal s t →
      potential5832 12 t ≤ potential5832 11 s + maskCost t := by
  simp only [potential5832,numPotential5832,h5832,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5832_11

private theorem steps5832 : ∀ a : Fin 12, ∀ s : ColumnMask (h5832 a.val),
    ∀ t : ColumnMask (h5832 (a.val+1)), ColumnLegal s t →
      potential5832 (a.val+1) t ≤ potential5832 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step5832_0
  · exact step5832_1
  · exact step5832_2
  · exact step5832_3
  · exact step5832_4
  · exact step5832_5
  · exact step5832_6
  · exact step5832_7
  · exact step5832_8
  · exact step5832_9
  · exact step5832_10
  · exact step5832_11

private theorem terminal5832 : ∀ s : ColumnMask (h5832 12),
    19 ≤ potential5832 12 s := by
  simp only [potential5832,numPotential5832,h5832,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_5832 : G1At 5832 := by
  have hh : ∀ a : Fin 13, h5832 a.val = colSize 5832 a.val := by decide
  have hg : g 5832 = 19 := by decide
  have cert : ColumnLowerCertificate 13 h5832 19 :=
    { potential := potential5832
      initial := initial5832
      step := by
        intro a ha s t hl
        exact steps5832 ⟨a,by omega⟩ s t hl
      terminal := terminal5832 }
  apply certificate_g1 (height := h5832) (w := 13) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_5832
end Erdos168G1.BaseCases
