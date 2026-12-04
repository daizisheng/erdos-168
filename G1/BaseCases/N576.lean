import G1.BaseData.N576
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial576 : ∀ s : ColumnMask (h576 0),
    potential576 0 s ≤ maskCost s := by
  simp only [potential576,numPotential576,h576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial576
private theorem step576_0 : ∀ s : ColumnMask (h576 0),
    ∀ t : ColumnMask (h576 1), ColumnLegal s t →
      potential576 1 t ≤ potential576 0 s + maskCost t := by
  simp only [potential576,numPotential576,h576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step576_0
private theorem step576_1 : ∀ s : ColumnMask (h576 1),
    ∀ t : ColumnMask (h576 2), ColumnLegal s t →
      potential576 2 t ≤ potential576 1 s + maskCost t := by
  simp only [potential576,numPotential576,h576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step576_1
private theorem step576_2 : ∀ s : ColumnMask (h576 2),
    ∀ t : ColumnMask (h576 3), ColumnLegal s t →
      potential576 3 t ≤ potential576 2 s + maskCost t := by
  simp only [potential576,numPotential576,h576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step576_2
private theorem step576_3 : ∀ s : ColumnMask (h576 3),
    ∀ t : ColumnMask (h576 4), ColumnLegal s t →
      potential576 4 t ≤ potential576 3 s + maskCost t := by
  simp only [potential576,numPotential576,h576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step576_3
private theorem step576_4 : ∀ s : ColumnMask (h576 4),
    ∀ t : ColumnMask (h576 5), ColumnLegal s t →
      potential576 5 t ≤ potential576 4 s + maskCost t := by
  simp only [potential576,numPotential576,h576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step576_4
private theorem step576_5 : ∀ s : ColumnMask (h576 5),
    ∀ t : ColumnMask (h576 6), ColumnLegal s t →
      potential576 6 t ≤ potential576 5 s + maskCost t := by
  simp only [potential576,numPotential576,h576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step576_5
private theorem step576_6 : ∀ s : ColumnMask (h576 6),
    ∀ t : ColumnMask (h576 7), ColumnLegal s t →
      potential576 7 t ≤ potential576 6 s + maskCost t := by
  simp only [potential576,numPotential576,h576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step576_6
private theorem step576_7 : ∀ s : ColumnMask (h576 7),
    ∀ t : ColumnMask (h576 8), ColumnLegal s t →
      potential576 8 t ≤ potential576 7 s + maskCost t := by
  simp only [potential576,numPotential576,h576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step576_7
private theorem step576_8 : ∀ s : ColumnMask (h576 8),
    ∀ t : ColumnMask (h576 9), ColumnLegal s t →
      potential576 9 t ≤ potential576 8 s + maskCost t := by
  simp only [potential576,numPotential576,h576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step576_8

private theorem steps576 : ∀ a : Fin 9, ∀ s : ColumnMask (h576 a.val),
    ∀ t : ColumnMask (h576 (a.val+1)), ColumnLegal s t →
      potential576 (a.val+1) t ≤ potential576 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step576_0
  · exact step576_1
  · exact step576_2
  · exact step576_3
  · exact step576_4
  · exact step576_5
  · exact step576_6
  · exact step576_7
  · exact step576_8

private theorem terminal576 : ∀ s : ColumnMask (h576 9),
    11 ≤ potential576 9 s := by
  simp only [potential576,numPotential576,h576,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_576 : G1At 576 := by
  have hh : ∀ a : Fin 10, h576 a.val = colSize 576 a.val := by decide
  have hg : g 576 = 11 := by decide
  have cert : ColumnLowerCertificate 10 h576 11 :=
    { potential := potential576
      initial := initial576
      step := by
        intro a ha s t hl
        exact steps576 ⟨a,by omega⟩ s t hl
      terminal := terminal576 }
  apply certificate_g1 (height := h576) (w := 10) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_576
end Erdos168G1.BaseCases
