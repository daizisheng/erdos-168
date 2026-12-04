import G1.BaseData.N11664
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial11664 : ∀ s : ColumnMask (h11664 0),
    potential11664 0 s ≤ maskCost s := by
  simp only [potential11664,numPotential11664,h11664,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial11664
private theorem step11664_0 : ∀ s : ColumnMask (h11664 0),
    ∀ t : ColumnMask (h11664 1), ColumnLegal s t →
      potential11664 1 t ≤ potential11664 0 s + maskCost t := by
  simp only [potential11664,numPotential11664,h11664,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step11664_0
private theorem step11664_1 : ∀ s : ColumnMask (h11664 1),
    ∀ t : ColumnMask (h11664 2), ColumnLegal s t →
      potential11664 2 t ≤ potential11664 1 s + maskCost t := by
  simp only [potential11664,numPotential11664,h11664,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step11664_1
private theorem step11664_2 : ∀ s : ColumnMask (h11664 2),
    ∀ t : ColumnMask (h11664 3), ColumnLegal s t →
      potential11664 3 t ≤ potential11664 2 s + maskCost t := by
  simp only [potential11664,numPotential11664,h11664,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step11664_2
private theorem step11664_3 : ∀ s : ColumnMask (h11664 3),
    ∀ t : ColumnMask (h11664 4), ColumnLegal s t →
      potential11664 4 t ≤ potential11664 3 s + maskCost t := by
  simp only [potential11664,numPotential11664,h11664,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step11664_3
private theorem step11664_4 : ∀ s : ColumnMask (h11664 4),
    ∀ t : ColumnMask (h11664 5), ColumnLegal s t →
      potential11664 5 t ≤ potential11664 4 s + maskCost t := by
  simp only [potential11664,numPotential11664,h11664,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step11664_4
private theorem step11664_5 : ∀ s : ColumnMask (h11664 5),
    ∀ t : ColumnMask (h11664 6), ColumnLegal s t →
      potential11664 6 t ≤ potential11664 5 s + maskCost t := by
  simp only [potential11664,numPotential11664,h11664,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step11664_5
private theorem step11664_6 : ∀ s : ColumnMask (h11664 6),
    ∀ t : ColumnMask (h11664 7), ColumnLegal s t →
      potential11664 7 t ≤ potential11664 6 s + maskCost t := by
  simp only [potential11664,numPotential11664,h11664,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step11664_6
private theorem step11664_7 : ∀ s : ColumnMask (h11664 7),
    ∀ t : ColumnMask (h11664 8), ColumnLegal s t →
      potential11664 8 t ≤ potential11664 7 s + maskCost t := by
  simp only [potential11664,numPotential11664,h11664,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step11664_7
private theorem step11664_8 : ∀ s : ColumnMask (h11664 8),
    ∀ t : ColumnMask (h11664 9), ColumnLegal s t →
      potential11664 9 t ≤ potential11664 8 s + maskCost t := by
  simp only [potential11664,numPotential11664,h11664,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step11664_8
private theorem step11664_9 : ∀ s : ColumnMask (h11664 9),
    ∀ t : ColumnMask (h11664 10), ColumnLegal s t →
      potential11664 10 t ≤ potential11664 9 s + maskCost t := by
  simp only [potential11664,numPotential11664,h11664,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step11664_9
private theorem step11664_10 : ∀ s : ColumnMask (h11664 10),
    ∀ t : ColumnMask (h11664 11), ColumnLegal s t →
      potential11664 11 t ≤ potential11664 10 s + maskCost t := by
  simp only [potential11664,numPotential11664,h11664,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step11664_10
private theorem step11664_11 : ∀ s : ColumnMask (h11664 11),
    ∀ t : ColumnMask (h11664 12), ColumnLegal s t →
      potential11664 12 t ≤ potential11664 11 s + maskCost t := by
  simp only [potential11664,numPotential11664,h11664,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step11664_11
private theorem step11664_12 : ∀ s : ColumnMask (h11664 12),
    ∀ t : ColumnMask (h11664 13), ColumnLegal s t →
      potential11664 13 t ≤ potential11664 12 s + maskCost t := by
  simp only [potential11664,numPotential11664,h11664,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step11664_12

private theorem steps11664 : ∀ a : Fin 13, ∀ s : ColumnMask (h11664 a.val),
    ∀ t : ColumnMask (h11664 (a.val+1)), ColumnLegal s t →
      potential11664 (a.val+1) t ≤ potential11664 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step11664_0
  · exact step11664_1
  · exact step11664_2
  · exact step11664_3
  · exact step11664_4
  · exact step11664_5
  · exact step11664_6
  · exact step11664_7
  · exact step11664_8
  · exact step11664_9
  · exact step11664_10
  · exact step11664_11
  · exact step11664_12

private theorem terminal11664 : ∀ s : ColumnMask (h11664 13),
    22 ≤ potential11664 13 s := by
  simp only [potential11664,numPotential11664,h11664,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_11664 : G1At 11664 := by
  have hh : ∀ a : Fin 14, h11664 a.val = colSize 11664 a.val := by decide
  have hg : g 11664 = 22 := by decide
  have cert : ColumnLowerCertificate 14 h11664 22 :=
    { potential := potential11664
      initial := initial11664
      step := by
        intro a ha s t hl
        exact steps11664 ⟨a,by omega⟩ s t hl
      terminal := terminal11664 }
  apply certificate_g1 (height := h11664) (w := 14) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_11664
end Erdos168G1.BaseCases
