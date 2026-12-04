import G1.BaseData.N27648
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial27648 : ∀ s : ColumnMask (h27648 0),
    potential27648 0 s ≤ maskCost s := by
  simp only [potential27648,numPotential27648,h27648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial27648
private theorem step27648_0 : ∀ s : ColumnMask (h27648 0),
    ∀ t : ColumnMask (h27648 1), ColumnLegal s t →
      potential27648 1 t ≤ potential27648 0 s + maskCost t := by
  simp only [potential27648,numPotential27648,h27648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step27648_0
private theorem step27648_1 : ∀ s : ColumnMask (h27648 1),
    ∀ t : ColumnMask (h27648 2), ColumnLegal s t →
      potential27648 2 t ≤ potential27648 1 s + maskCost t := by
  simp only [potential27648,numPotential27648,h27648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step27648_1
private theorem step27648_2 : ∀ s : ColumnMask (h27648 2),
    ∀ t : ColumnMask (h27648 3), ColumnLegal s t →
      potential27648 3 t ≤ potential27648 2 s + maskCost t := by
  simp only [potential27648,numPotential27648,h27648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step27648_2
private theorem step27648_3 : ∀ s : ColumnMask (h27648 3),
    ∀ t : ColumnMask (h27648 4), ColumnLegal s t →
      potential27648 4 t ≤ potential27648 3 s + maskCost t := by
  simp only [potential27648,numPotential27648,h27648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step27648_3
private theorem step27648_4 : ∀ s : ColumnMask (h27648 4),
    ∀ t : ColumnMask (h27648 5), ColumnLegal s t →
      potential27648 5 t ≤ potential27648 4 s + maskCost t := by
  simp only [potential27648,numPotential27648,h27648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step27648_4
private theorem step27648_5 : ∀ s : ColumnMask (h27648 5),
    ∀ t : ColumnMask (h27648 6), ColumnLegal s t →
      potential27648 6 t ≤ potential27648 5 s + maskCost t := by
  simp only [potential27648,numPotential27648,h27648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step27648_5
private theorem step27648_6 : ∀ s : ColumnMask (h27648 6),
    ∀ t : ColumnMask (h27648 7), ColumnLegal s t →
      potential27648 7 t ≤ potential27648 6 s + maskCost t := by
  simp only [potential27648,numPotential27648,h27648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step27648_6
private theorem step27648_7 : ∀ s : ColumnMask (h27648 7),
    ∀ t : ColumnMask (h27648 8), ColumnLegal s t →
      potential27648 8 t ≤ potential27648 7 s + maskCost t := by
  simp only [potential27648,numPotential27648,h27648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step27648_7
private theorem step27648_8 : ∀ s : ColumnMask (h27648 8),
    ∀ t : ColumnMask (h27648 9), ColumnLegal s t →
      potential27648 9 t ≤ potential27648 8 s + maskCost t := by
  simp only [potential27648,numPotential27648,h27648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step27648_8
private theorem step27648_9 : ∀ s : ColumnMask (h27648 9),
    ∀ t : ColumnMask (h27648 10), ColumnLegal s t →
      potential27648 10 t ≤ potential27648 9 s + maskCost t := by
  simp only [potential27648,numPotential27648,h27648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step27648_9
private theorem step27648_10 : ∀ s : ColumnMask (h27648 10),
    ∀ t : ColumnMask (h27648 11), ColumnLegal s t →
      potential27648 11 t ≤ potential27648 10 s + maskCost t := by
  simp only [potential27648,numPotential27648,h27648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step27648_10
private theorem step27648_11 : ∀ s : ColumnMask (h27648 11),
    ∀ t : ColumnMask (h27648 12), ColumnLegal s t →
      potential27648 12 t ≤ potential27648 11 s + maskCost t := by
  simp only [potential27648,numPotential27648,h27648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step27648_11
private theorem step27648_12 : ∀ s : ColumnMask (h27648 12),
    ∀ t : ColumnMask (h27648 13), ColumnLegal s t →
      potential27648 13 t ≤ potential27648 12 s + maskCost t := by
  simp only [potential27648,numPotential27648,h27648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step27648_12
private theorem step27648_13 : ∀ s : ColumnMask (h27648 13),
    ∀ t : ColumnMask (h27648 14), ColumnLegal s t →
      potential27648 14 t ≤ potential27648 13 s + maskCost t := by
  simp only [potential27648,numPotential27648,h27648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step27648_13

private theorem steps27648 : ∀ a : Fin 14, ∀ s : ColumnMask (h27648 a.val),
    ∀ t : ColumnMask (h27648 (a.val+1)), ColumnLegal s t →
      potential27648 (a.val+1) t ≤ potential27648 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step27648_0
  · exact step27648_1
  · exact step27648_2
  · exact step27648_3
  · exact step27648_4
  · exact step27648_5
  · exact step27648_6
  · exact step27648_7
  · exact step27648_8
  · exact step27648_9
  · exact step27648_10
  · exact step27648_11
  · exact step27648_12
  · exact step27648_13

private theorem terminal27648 : ∀ s : ColumnMask (h27648 14),
    27 ≤ potential27648 14 s := by
  simp only [potential27648,numPotential27648,h27648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_27648 : G1At 27648 := by
  have hh : ∀ a : Fin 15, h27648 a.val = colSize 27648 a.val := by decide
  have hg : g 27648 = 27 := by decide
  have cert : ColumnLowerCertificate 15 h27648 27 :=
    { potential := potential27648
      initial := initial27648
      step := by
        intro a ha s t hl
        exact steps27648 ⟨a,by omega⟩ s t hl
      terminal := terminal27648 }
  apply certificate_g1 (height := h27648) (w := 15) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_27648
end Erdos168G1.BaseCases
