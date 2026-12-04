import G1.BaseData.N15552
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial15552 : ∀ s : ColumnMask (h15552 0),
    potential15552 0 s ≤ maskCost s := by
  simp only [potential15552,numPotential15552,h15552,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial15552
private theorem step15552_0 : ∀ s : ColumnMask (h15552 0),
    ∀ t : ColumnMask (h15552 1), ColumnLegal s t →
      potential15552 1 t ≤ potential15552 0 s + maskCost t := by
  simp only [potential15552,numPotential15552,h15552,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step15552_0
private theorem step15552_1 : ∀ s : ColumnMask (h15552 1),
    ∀ t : ColumnMask (h15552 2), ColumnLegal s t →
      potential15552 2 t ≤ potential15552 1 s + maskCost t := by
  simp only [potential15552,numPotential15552,h15552,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step15552_1
private theorem step15552_2 : ∀ s : ColumnMask (h15552 2),
    ∀ t : ColumnMask (h15552 3), ColumnLegal s t →
      potential15552 3 t ≤ potential15552 2 s + maskCost t := by
  simp only [potential15552,numPotential15552,h15552,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step15552_2
private theorem step15552_3 : ∀ s : ColumnMask (h15552 3),
    ∀ t : ColumnMask (h15552 4), ColumnLegal s t →
      potential15552 4 t ≤ potential15552 3 s + maskCost t := by
  simp only [potential15552,numPotential15552,h15552,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step15552_3
private theorem step15552_4 : ∀ s : ColumnMask (h15552 4),
    ∀ t : ColumnMask (h15552 5), ColumnLegal s t →
      potential15552 5 t ≤ potential15552 4 s + maskCost t := by
  simp only [potential15552,numPotential15552,h15552,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step15552_4
private theorem step15552_5 : ∀ s : ColumnMask (h15552 5),
    ∀ t : ColumnMask (h15552 6), ColumnLegal s t →
      potential15552 6 t ≤ potential15552 5 s + maskCost t := by
  simp only [potential15552,numPotential15552,h15552,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step15552_5
private theorem step15552_6 : ∀ s : ColumnMask (h15552 6),
    ∀ t : ColumnMask (h15552 7), ColumnLegal s t →
      potential15552 7 t ≤ potential15552 6 s + maskCost t := by
  simp only [potential15552,numPotential15552,h15552,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step15552_6
private theorem step15552_7 : ∀ s : ColumnMask (h15552 7),
    ∀ t : ColumnMask (h15552 8), ColumnLegal s t →
      potential15552 8 t ≤ potential15552 7 s + maskCost t := by
  simp only [potential15552,numPotential15552,h15552,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step15552_7
private theorem step15552_8 : ∀ s : ColumnMask (h15552 8),
    ∀ t : ColumnMask (h15552 9), ColumnLegal s t →
      potential15552 9 t ≤ potential15552 8 s + maskCost t := by
  simp only [potential15552,numPotential15552,h15552,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step15552_8
private theorem step15552_9 : ∀ s : ColumnMask (h15552 9),
    ∀ t : ColumnMask (h15552 10), ColumnLegal s t →
      potential15552 10 t ≤ potential15552 9 s + maskCost t := by
  simp only [potential15552,numPotential15552,h15552,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step15552_9
private theorem step15552_10 : ∀ s : ColumnMask (h15552 10),
    ∀ t : ColumnMask (h15552 11), ColumnLegal s t →
      potential15552 11 t ≤ potential15552 10 s + maskCost t := by
  simp only [potential15552,numPotential15552,h15552,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step15552_10
private theorem step15552_11 : ∀ s : ColumnMask (h15552 11),
    ∀ t : ColumnMask (h15552 12), ColumnLegal s t →
      potential15552 12 t ≤ potential15552 11 s + maskCost t := by
  simp only [potential15552,numPotential15552,h15552,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step15552_11
private theorem step15552_12 : ∀ s : ColumnMask (h15552 12),
    ∀ t : ColumnMask (h15552 13), ColumnLegal s t →
      potential15552 13 t ≤ potential15552 12 s + maskCost t := by
  simp only [potential15552,numPotential15552,h15552,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step15552_12

private theorem steps15552 : ∀ a : Fin 13, ∀ s : ColumnMask (h15552 a.val),
    ∀ t : ColumnMask (h15552 (a.val+1)), ColumnLegal s t →
      potential15552 (a.val+1) t ≤ potential15552 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step15552_0
  · exact step15552_1
  · exact step15552_2
  · exact step15552_3
  · exact step15552_4
  · exact step15552_5
  · exact step15552_6
  · exact step15552_7
  · exact step15552_8
  · exact step15552_9
  · exact step15552_10
  · exact step15552_11
  · exact step15552_12

private theorem terminal15552 : ∀ s : ColumnMask (h15552 13),
    24 ≤ potential15552 13 s := by
  simp only [potential15552,numPotential15552,h15552,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_15552 : G1At 15552 := by
  have hh : ∀ a : Fin 14, h15552 a.val = colSize 15552 a.val := by decide
  have hg : g 15552 = 24 := by decide
  have cert : ColumnLowerCertificate 14 h15552 24 :=
    { potential := potential15552
      initial := initial15552
      step := by
        intro a ha s t hl
        exact steps15552 ⟨a,by omega⟩ s t hl
      terminal := terminal15552 }
  apply certificate_g1 (height := h15552) (w := 14) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_15552
end Erdos168G1.BaseCases
