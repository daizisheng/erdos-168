import G1.BaseData.N2187
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial2187 : ∀ s : ColumnMask (h2187 0),
    potential2187 0 s ≤ maskCost s := by
  simp only [potential2187,numPotential2187,h2187,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial2187
private theorem step2187_0 : ∀ s : ColumnMask (h2187 0),
    ∀ t : ColumnMask (h2187 1), ColumnLegal s t →
      potential2187 1 t ≤ potential2187 0 s + maskCost t := by
  simp only [potential2187,numPotential2187,h2187,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2187_0
private theorem step2187_1 : ∀ s : ColumnMask (h2187 1),
    ∀ t : ColumnMask (h2187 2), ColumnLegal s t →
      potential2187 2 t ≤ potential2187 1 s + maskCost t := by
  simp only [potential2187,numPotential2187,h2187,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2187_1
private theorem step2187_2 : ∀ s : ColumnMask (h2187 2),
    ∀ t : ColumnMask (h2187 3), ColumnLegal s t →
      potential2187 3 t ≤ potential2187 2 s + maskCost t := by
  simp only [potential2187,numPotential2187,h2187,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2187_2
private theorem step2187_3 : ∀ s : ColumnMask (h2187 3),
    ∀ t : ColumnMask (h2187 4), ColumnLegal s t →
      potential2187 4 t ≤ potential2187 3 s + maskCost t := by
  simp only [potential2187,numPotential2187,h2187,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2187_3
private theorem step2187_4 : ∀ s : ColumnMask (h2187 4),
    ∀ t : ColumnMask (h2187 5), ColumnLegal s t →
      potential2187 5 t ≤ potential2187 4 s + maskCost t := by
  simp only [potential2187,numPotential2187,h2187,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2187_4
private theorem step2187_5 : ∀ s : ColumnMask (h2187 5),
    ∀ t : ColumnMask (h2187 6), ColumnLegal s t →
      potential2187 6 t ≤ potential2187 5 s + maskCost t := by
  simp only [potential2187,numPotential2187,h2187,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2187_5
private theorem step2187_6 : ∀ s : ColumnMask (h2187 6),
    ∀ t : ColumnMask (h2187 7), ColumnLegal s t →
      potential2187 7 t ≤ potential2187 6 s + maskCost t := by
  simp only [potential2187,numPotential2187,h2187,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2187_6
private theorem step2187_7 : ∀ s : ColumnMask (h2187 7),
    ∀ t : ColumnMask (h2187 8), ColumnLegal s t →
      potential2187 8 t ≤ potential2187 7 s + maskCost t := by
  simp only [potential2187,numPotential2187,h2187,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2187_7
private theorem step2187_8 : ∀ s : ColumnMask (h2187 8),
    ∀ t : ColumnMask (h2187 9), ColumnLegal s t →
      potential2187 9 t ≤ potential2187 8 s + maskCost t := by
  simp only [potential2187,numPotential2187,h2187,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2187_8
private theorem step2187_9 : ∀ s : ColumnMask (h2187 9),
    ∀ t : ColumnMask (h2187 10), ColumnLegal s t →
      potential2187 10 t ≤ potential2187 9 s + maskCost t := by
  simp only [potential2187,numPotential2187,h2187,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2187_9
private theorem step2187_10 : ∀ s : ColumnMask (h2187 10),
    ∀ t : ColumnMask (h2187 11), ColumnLegal s t →
      potential2187 11 t ≤ potential2187 10 s + maskCost t := by
  simp only [potential2187,numPotential2187,h2187,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2187_10

private theorem steps2187 : ∀ a : Fin 11, ∀ s : ColumnMask (h2187 a.val),
    ∀ t : ColumnMask (h2187 (a.val+1)), ColumnLegal s t →
      potential2187 (a.val+1) t ≤ potential2187 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step2187_0
  · exact step2187_1
  · exact step2187_2
  · exact step2187_3
  · exact step2187_4
  · exact step2187_5
  · exact step2187_6
  · exact step2187_7
  · exact step2187_8
  · exact step2187_9
  · exact step2187_10

private theorem terminal2187 : ∀ s : ColumnMask (h2187 11),
    16 ≤ potential2187 11 s := by
  simp only [potential2187,numPotential2187,h2187,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_2187 : G1At 2187 := by
  have hh : ∀ a : Fin 12, h2187 a.val = colSize 2187 a.val := by decide
  have hg : g 2187 = 16 := by decide
  have cert : ColumnLowerCertificate 12 h2187 16 :=
    { potential := potential2187
      initial := initial2187
      step := by
        intro a ha s t hl
        exact steps2187 ⟨a,by omega⟩ s t hl
      terminal := terminal2187 }
  apply certificate_g1 (height := h2187) (w := 12) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_2187
end Erdos168G1.BaseCases
