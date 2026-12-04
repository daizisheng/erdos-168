import G1.BaseData.N2048
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial2048 : ∀ s : ColumnMask (h2048 0),
    potential2048 0 s ≤ maskCost s := by
  simp only [potential2048,numPotential2048,h2048,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial2048
private theorem step2048_0 : ∀ s : ColumnMask (h2048 0),
    ∀ t : ColumnMask (h2048 1), ColumnLegal s t →
      potential2048 1 t ≤ potential2048 0 s + maskCost t := by
  simp only [potential2048,numPotential2048,h2048,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2048_0
private theorem step2048_1 : ∀ s : ColumnMask (h2048 1),
    ∀ t : ColumnMask (h2048 2), ColumnLegal s t →
      potential2048 2 t ≤ potential2048 1 s + maskCost t := by
  simp only [potential2048,numPotential2048,h2048,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2048_1
private theorem step2048_2 : ∀ s : ColumnMask (h2048 2),
    ∀ t : ColumnMask (h2048 3), ColumnLegal s t →
      potential2048 3 t ≤ potential2048 2 s + maskCost t := by
  simp only [potential2048,numPotential2048,h2048,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2048_2
private theorem step2048_3 : ∀ s : ColumnMask (h2048 3),
    ∀ t : ColumnMask (h2048 4), ColumnLegal s t →
      potential2048 4 t ≤ potential2048 3 s + maskCost t := by
  simp only [potential2048,numPotential2048,h2048,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2048_3
private theorem step2048_4 : ∀ s : ColumnMask (h2048 4),
    ∀ t : ColumnMask (h2048 5), ColumnLegal s t →
      potential2048 5 t ≤ potential2048 4 s + maskCost t := by
  simp only [potential2048,numPotential2048,h2048,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2048_4
private theorem step2048_5 : ∀ s : ColumnMask (h2048 5),
    ∀ t : ColumnMask (h2048 6), ColumnLegal s t →
      potential2048 6 t ≤ potential2048 5 s + maskCost t := by
  simp only [potential2048,numPotential2048,h2048,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2048_5
private theorem step2048_6 : ∀ s : ColumnMask (h2048 6),
    ∀ t : ColumnMask (h2048 7), ColumnLegal s t →
      potential2048 7 t ≤ potential2048 6 s + maskCost t := by
  simp only [potential2048,numPotential2048,h2048,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2048_6
private theorem step2048_7 : ∀ s : ColumnMask (h2048 7),
    ∀ t : ColumnMask (h2048 8), ColumnLegal s t →
      potential2048 8 t ≤ potential2048 7 s + maskCost t := by
  simp only [potential2048,numPotential2048,h2048,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2048_7
private theorem step2048_8 : ∀ s : ColumnMask (h2048 8),
    ∀ t : ColumnMask (h2048 9), ColumnLegal s t →
      potential2048 9 t ≤ potential2048 8 s + maskCost t := by
  simp only [potential2048,numPotential2048,h2048,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2048_8
private theorem step2048_9 : ∀ s : ColumnMask (h2048 9),
    ∀ t : ColumnMask (h2048 10), ColumnLegal s t →
      potential2048 10 t ≤ potential2048 9 s + maskCost t := by
  simp only [potential2048,numPotential2048,h2048,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2048_9
private theorem step2048_10 : ∀ s : ColumnMask (h2048 10),
    ∀ t : ColumnMask (h2048 11), ColumnLegal s t →
      potential2048 11 t ≤ potential2048 10 s + maskCost t := by
  simp only [potential2048,numPotential2048,h2048,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2048_10

private theorem steps2048 : ∀ a : Fin 11, ∀ s : ColumnMask (h2048 a.val),
    ∀ t : ColumnMask (h2048 (a.val+1)), ColumnLegal s t →
      potential2048 (a.val+1) t ≤ potential2048 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step2048_0
  · exact step2048_1
  · exact step2048_2
  · exact step2048_3
  · exact step2048_4
  · exact step2048_5
  · exact step2048_6
  · exact step2048_7
  · exact step2048_8
  · exact step2048_9
  · exact step2048_10

private theorem terminal2048 : ∀ s : ColumnMask (h2048 11),
    15 ≤ potential2048 11 s := by
  simp only [potential2048,numPotential2048,h2048,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_2048 : G1At 2048 := by
  have hh : ∀ a : Fin 12, h2048 a.val = colSize 2048 a.val := by decide
  have hg : g 2048 = 15 := by decide
  have cert : ColumnLowerCertificate 12 h2048 15 :=
    { potential := potential2048
      initial := initial2048
      step := by
        intro a ha s t hl
        exact steps2048 ⟨a,by omega⟩ s t hl
      terminal := terminal2048 }
  apply certificate_g1 (height := h2048) (w := 12) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_2048
end Erdos168G1.BaseCases
