import G1.BaseData.N7776
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial7776 : ∀ s : ColumnMask (h7776 0),
    potential7776 0 s ≤ maskCost s := by
  simp only [potential7776,numPotential7776,h7776,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial7776
private theorem step7776_0 : ∀ s : ColumnMask (h7776 0),
    ∀ t : ColumnMask (h7776 1), ColumnLegal s t →
      potential7776 1 t ≤ potential7776 0 s + maskCost t := by
  simp only [potential7776,numPotential7776,h7776,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step7776_0
private theorem step7776_1 : ∀ s : ColumnMask (h7776 1),
    ∀ t : ColumnMask (h7776 2), ColumnLegal s t →
      potential7776 2 t ≤ potential7776 1 s + maskCost t := by
  simp only [potential7776,numPotential7776,h7776,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step7776_1
private theorem step7776_2 : ∀ s : ColumnMask (h7776 2),
    ∀ t : ColumnMask (h7776 3), ColumnLegal s t →
      potential7776 3 t ≤ potential7776 2 s + maskCost t := by
  simp only [potential7776,numPotential7776,h7776,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step7776_2
private theorem step7776_3 : ∀ s : ColumnMask (h7776 3),
    ∀ t : ColumnMask (h7776 4), ColumnLegal s t →
      potential7776 4 t ≤ potential7776 3 s + maskCost t := by
  simp only [potential7776,numPotential7776,h7776,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step7776_3
private theorem step7776_4 : ∀ s : ColumnMask (h7776 4),
    ∀ t : ColumnMask (h7776 5), ColumnLegal s t →
      potential7776 5 t ≤ potential7776 4 s + maskCost t := by
  simp only [potential7776,numPotential7776,h7776,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step7776_4
private theorem step7776_5 : ∀ s : ColumnMask (h7776 5),
    ∀ t : ColumnMask (h7776 6), ColumnLegal s t →
      potential7776 6 t ≤ potential7776 5 s + maskCost t := by
  simp only [potential7776,numPotential7776,h7776,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step7776_5
private theorem step7776_6 : ∀ s : ColumnMask (h7776 6),
    ∀ t : ColumnMask (h7776 7), ColumnLegal s t →
      potential7776 7 t ≤ potential7776 6 s + maskCost t := by
  simp only [potential7776,numPotential7776,h7776,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step7776_6
private theorem step7776_7 : ∀ s : ColumnMask (h7776 7),
    ∀ t : ColumnMask (h7776 8), ColumnLegal s t →
      potential7776 8 t ≤ potential7776 7 s + maskCost t := by
  simp only [potential7776,numPotential7776,h7776,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step7776_7
private theorem step7776_8 : ∀ s : ColumnMask (h7776 8),
    ∀ t : ColumnMask (h7776 9), ColumnLegal s t →
      potential7776 9 t ≤ potential7776 8 s + maskCost t := by
  simp only [potential7776,numPotential7776,h7776,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step7776_8
private theorem step7776_9 : ∀ s : ColumnMask (h7776 9),
    ∀ t : ColumnMask (h7776 10), ColumnLegal s t →
      potential7776 10 t ≤ potential7776 9 s + maskCost t := by
  simp only [potential7776,numPotential7776,h7776,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step7776_9
private theorem step7776_10 : ∀ s : ColumnMask (h7776 10),
    ∀ t : ColumnMask (h7776 11), ColumnLegal s t →
      potential7776 11 t ≤ potential7776 10 s + maskCost t := by
  simp only [potential7776,numPotential7776,h7776,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step7776_10
private theorem step7776_11 : ∀ s : ColumnMask (h7776 11),
    ∀ t : ColumnMask (h7776 12), ColumnLegal s t →
      potential7776 12 t ≤ potential7776 11 s + maskCost t := by
  simp only [potential7776,numPotential7776,h7776,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step7776_11

private theorem steps7776 : ∀ a : Fin 12, ∀ s : ColumnMask (h7776 a.val),
    ∀ t : ColumnMask (h7776 (a.val+1)), ColumnLegal s t →
      potential7776 (a.val+1) t ≤ potential7776 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step7776_0
  · exact step7776_1
  · exact step7776_2
  · exact step7776_3
  · exact step7776_4
  · exact step7776_5
  · exact step7776_6
  · exact step7776_7
  · exact step7776_8
  · exact step7776_9
  · exact step7776_10
  · exact step7776_11

private theorem terminal7776 : ∀ s : ColumnMask (h7776 12),
    21 ≤ potential7776 12 s := by
  simp only [potential7776,numPotential7776,h7776,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_7776 : G1At 7776 := by
  have hh : ∀ a : Fin 13, h7776 a.val = colSize 7776 a.val := by decide
  have hg : g 7776 = 21 := by decide
  have cert : ColumnLowerCertificate 13 h7776 21 :=
    { potential := potential7776
      initial := initial7776
      step := by
        intro a ha s t hl
        exact steps7776 ⟨a,by omega⟩ s t hl
      terminal := terminal7776 }
  apply certificate_g1 (height := h7776) (w := 13) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_7776
end Erdos168G1.BaseCases
