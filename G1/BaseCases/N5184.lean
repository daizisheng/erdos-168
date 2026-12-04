import G1.BaseData.N5184
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial5184 : ∀ s : ColumnMask (h5184 0),
    potential5184 0 s ≤ maskCost s := by
  simp only [potential5184,numPotential5184,h5184,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial5184
private theorem step5184_0 : ∀ s : ColumnMask (h5184 0),
    ∀ t : ColumnMask (h5184 1), ColumnLegal s t →
      potential5184 1 t ≤ potential5184 0 s + maskCost t := by
  simp only [potential5184,numPotential5184,h5184,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5184_0
private theorem step5184_1 : ∀ s : ColumnMask (h5184 1),
    ∀ t : ColumnMask (h5184 2), ColumnLegal s t →
      potential5184 2 t ≤ potential5184 1 s + maskCost t := by
  simp only [potential5184,numPotential5184,h5184,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5184_1
private theorem step5184_2 : ∀ s : ColumnMask (h5184 2),
    ∀ t : ColumnMask (h5184 3), ColumnLegal s t →
      potential5184 3 t ≤ potential5184 2 s + maskCost t := by
  simp only [potential5184,numPotential5184,h5184,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5184_2
private theorem step5184_3 : ∀ s : ColumnMask (h5184 3),
    ∀ t : ColumnMask (h5184 4), ColumnLegal s t →
      potential5184 4 t ≤ potential5184 3 s + maskCost t := by
  simp only [potential5184,numPotential5184,h5184,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5184_3
private theorem step5184_4 : ∀ s : ColumnMask (h5184 4),
    ∀ t : ColumnMask (h5184 5), ColumnLegal s t →
      potential5184 5 t ≤ potential5184 4 s + maskCost t := by
  simp only [potential5184,numPotential5184,h5184,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5184_4
private theorem step5184_5 : ∀ s : ColumnMask (h5184 5),
    ∀ t : ColumnMask (h5184 6), ColumnLegal s t →
      potential5184 6 t ≤ potential5184 5 s + maskCost t := by
  simp only [potential5184,numPotential5184,h5184,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5184_5
private theorem step5184_6 : ∀ s : ColumnMask (h5184 6),
    ∀ t : ColumnMask (h5184 7), ColumnLegal s t →
      potential5184 7 t ≤ potential5184 6 s + maskCost t := by
  simp only [potential5184,numPotential5184,h5184,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5184_6
private theorem step5184_7 : ∀ s : ColumnMask (h5184 7),
    ∀ t : ColumnMask (h5184 8), ColumnLegal s t →
      potential5184 8 t ≤ potential5184 7 s + maskCost t := by
  simp only [potential5184,numPotential5184,h5184,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5184_7
private theorem step5184_8 : ∀ s : ColumnMask (h5184 8),
    ∀ t : ColumnMask (h5184 9), ColumnLegal s t →
      potential5184 9 t ≤ potential5184 8 s + maskCost t := by
  simp only [potential5184,numPotential5184,h5184,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5184_8
private theorem step5184_9 : ∀ s : ColumnMask (h5184 9),
    ∀ t : ColumnMask (h5184 10), ColumnLegal s t →
      potential5184 10 t ≤ potential5184 9 s + maskCost t := by
  simp only [potential5184,numPotential5184,h5184,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5184_9
private theorem step5184_10 : ∀ s : ColumnMask (h5184 10),
    ∀ t : ColumnMask (h5184 11), ColumnLegal s t →
      potential5184 11 t ≤ potential5184 10 s + maskCost t := by
  simp only [potential5184,numPotential5184,h5184,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5184_10
private theorem step5184_11 : ∀ s : ColumnMask (h5184 11),
    ∀ t : ColumnMask (h5184 12), ColumnLegal s t →
      potential5184 12 t ≤ potential5184 11 s + maskCost t := by
  simp only [potential5184,numPotential5184,h5184,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step5184_11

private theorem steps5184 : ∀ a : Fin 12, ∀ s : ColumnMask (h5184 a.val),
    ∀ t : ColumnMask (h5184 (a.val+1)), ColumnLegal s t →
      potential5184 (a.val+1) t ≤ potential5184 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step5184_0
  · exact step5184_1
  · exact step5184_2
  · exact step5184_3
  · exact step5184_4
  · exact step5184_5
  · exact step5184_6
  · exact step5184_7
  · exact step5184_8
  · exact step5184_9
  · exact step5184_10
  · exact step5184_11

private theorem terminal5184 : ∀ s : ColumnMask (h5184 12),
    19 ≤ potential5184 12 s := by
  simp only [potential5184,numPotential5184,h5184,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_5184 : G1At 5184 := by
  have hh : ∀ a : Fin 13, h5184 a.val = colSize 5184 a.val := by decide
  have hg : g 5184 = 19 := by decide
  have cert : ColumnLowerCertificate 13 h5184 19 :=
    { potential := potential5184
      initial := initial5184
      step := by
        intro a ha s t hl
        exact steps5184 ⟨a,by omega⟩ s t hl
      terminal := terminal5184 }
  apply certificate_g1 (height := h5184) (w := 13) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_5184
end Erdos168G1.BaseCases
