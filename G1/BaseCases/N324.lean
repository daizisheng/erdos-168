import G1.BaseData.N324
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial324 : ∀ s : ColumnMask (h324 0),
    potential324 0 s ≤ maskCost s := by
  simp only [potential324,numPotential324,h324,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial324
private theorem step324_0 : ∀ s : ColumnMask (h324 0),
    ∀ t : ColumnMask (h324 1), ColumnLegal s t →
      potential324 1 t ≤ potential324 0 s + maskCost t := by
  simp only [potential324,numPotential324,h324,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step324_0
private theorem step324_1 : ∀ s : ColumnMask (h324 1),
    ∀ t : ColumnMask (h324 2), ColumnLegal s t →
      potential324 2 t ≤ potential324 1 s + maskCost t := by
  simp only [potential324,numPotential324,h324,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step324_1
private theorem step324_2 : ∀ s : ColumnMask (h324 2),
    ∀ t : ColumnMask (h324 3), ColumnLegal s t →
      potential324 3 t ≤ potential324 2 s + maskCost t := by
  simp only [potential324,numPotential324,h324,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step324_2
private theorem step324_3 : ∀ s : ColumnMask (h324 3),
    ∀ t : ColumnMask (h324 4), ColumnLegal s t →
      potential324 4 t ≤ potential324 3 s + maskCost t := by
  simp only [potential324,numPotential324,h324,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step324_3
private theorem step324_4 : ∀ s : ColumnMask (h324 4),
    ∀ t : ColumnMask (h324 5), ColumnLegal s t →
      potential324 5 t ≤ potential324 4 s + maskCost t := by
  simp only [potential324,numPotential324,h324,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step324_4
private theorem step324_5 : ∀ s : ColumnMask (h324 5),
    ∀ t : ColumnMask (h324 6), ColumnLegal s t →
      potential324 6 t ≤ potential324 5 s + maskCost t := by
  simp only [potential324,numPotential324,h324,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step324_5
private theorem step324_6 : ∀ s : ColumnMask (h324 6),
    ∀ t : ColumnMask (h324 7), ColumnLegal s t →
      potential324 7 t ≤ potential324 6 s + maskCost t := by
  simp only [potential324,numPotential324,h324,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step324_6
private theorem step324_7 : ∀ s : ColumnMask (h324 7),
    ∀ t : ColumnMask (h324 8), ColumnLegal s t →
      potential324 8 t ≤ potential324 7 s + maskCost t := by
  simp only [potential324,numPotential324,h324,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step324_7

private theorem steps324 : ∀ a : Fin 8, ∀ s : ColumnMask (h324 a.val),
    ∀ t : ColumnMask (h324 (a.val+1)), ColumnLegal s t →
      potential324 (a.val+1) t ≤ potential324 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step324_0
  · exact step324_1
  · exact step324_2
  · exact step324_3
  · exact step324_4
  · exact step324_5
  · exact step324_6
  · exact step324_7

private theorem terminal324 : ∀ s : ColumnMask (h324 8),
    9 ≤ potential324 8 s := by
  simp only [potential324,numPotential324,h324,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_324 : G1At 324 := by
  have hh : ∀ a : Fin 9, h324 a.val = colSize 324 a.val := by decide
  have hg : g 324 = 9 := by decide
  have cert : ColumnLowerCertificate 9 h324 9 :=
    { potential := potential324
      initial := initial324
      step := by
        intro a ha s t hl
        exact steps324 ⟨a,by omega⟩ s t hl
      terminal := terminal324 }
  apply certificate_g1 (height := h324) (w := 9) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_324
end Erdos168G1.BaseCases
