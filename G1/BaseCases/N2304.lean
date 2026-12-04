import G1.BaseData.N2304
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial2304 : ∀ s : ColumnMask (h2304 0),
    potential2304 0 s ≤ maskCost s := by
  simp only [potential2304,numPotential2304,h2304,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial2304
private theorem step2304_0 : ∀ s : ColumnMask (h2304 0),
    ∀ t : ColumnMask (h2304 1), ColumnLegal s t →
      potential2304 1 t ≤ potential2304 0 s + maskCost t := by
  simp only [potential2304,numPotential2304,h2304,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2304_0
private theorem step2304_1 : ∀ s : ColumnMask (h2304 1),
    ∀ t : ColumnMask (h2304 2), ColumnLegal s t →
      potential2304 2 t ≤ potential2304 1 s + maskCost t := by
  simp only [potential2304,numPotential2304,h2304,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2304_1
private theorem step2304_2 : ∀ s : ColumnMask (h2304 2),
    ∀ t : ColumnMask (h2304 3), ColumnLegal s t →
      potential2304 3 t ≤ potential2304 2 s + maskCost t := by
  simp only [potential2304,numPotential2304,h2304,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2304_2
private theorem step2304_3 : ∀ s : ColumnMask (h2304 3),
    ∀ t : ColumnMask (h2304 4), ColumnLegal s t →
      potential2304 4 t ≤ potential2304 3 s + maskCost t := by
  simp only [potential2304,numPotential2304,h2304,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2304_3
private theorem step2304_4 : ∀ s : ColumnMask (h2304 4),
    ∀ t : ColumnMask (h2304 5), ColumnLegal s t →
      potential2304 5 t ≤ potential2304 4 s + maskCost t := by
  simp only [potential2304,numPotential2304,h2304,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2304_4
private theorem step2304_5 : ∀ s : ColumnMask (h2304 5),
    ∀ t : ColumnMask (h2304 6), ColumnLegal s t →
      potential2304 6 t ≤ potential2304 5 s + maskCost t := by
  simp only [potential2304,numPotential2304,h2304,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2304_5
private theorem step2304_6 : ∀ s : ColumnMask (h2304 6),
    ∀ t : ColumnMask (h2304 7), ColumnLegal s t →
      potential2304 7 t ≤ potential2304 6 s + maskCost t := by
  simp only [potential2304,numPotential2304,h2304,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2304_6
private theorem step2304_7 : ∀ s : ColumnMask (h2304 7),
    ∀ t : ColumnMask (h2304 8), ColumnLegal s t →
      potential2304 8 t ≤ potential2304 7 s + maskCost t := by
  simp only [potential2304,numPotential2304,h2304,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2304_7
private theorem step2304_8 : ∀ s : ColumnMask (h2304 8),
    ∀ t : ColumnMask (h2304 9), ColumnLegal s t →
      potential2304 9 t ≤ potential2304 8 s + maskCost t := by
  simp only [potential2304,numPotential2304,h2304,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2304_8
private theorem step2304_9 : ∀ s : ColumnMask (h2304 9),
    ∀ t : ColumnMask (h2304 10), ColumnLegal s t →
      potential2304 10 t ≤ potential2304 9 s + maskCost t := by
  simp only [potential2304,numPotential2304,h2304,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2304_9
private theorem step2304_10 : ∀ s : ColumnMask (h2304 10),
    ∀ t : ColumnMask (h2304 11), ColumnLegal s t →
      potential2304 11 t ≤ potential2304 10 s + maskCost t := by
  simp only [potential2304,numPotential2304,h2304,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2304_10

private theorem steps2304 : ∀ a : Fin 11, ∀ s : ColumnMask (h2304 a.val),
    ∀ t : ColumnMask (h2304 (a.val+1)), ColumnLegal s t →
      potential2304 (a.val+1) t ≤ potential2304 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step2304_0
  · exact step2304_1
  · exact step2304_2
  · exact step2304_3
  · exact step2304_4
  · exact step2304_5
  · exact step2304_6
  · exact step2304_7
  · exact step2304_8
  · exact step2304_9
  · exact step2304_10

private theorem terminal2304 : ∀ s : ColumnMask (h2304 11),
    16 ≤ potential2304 11 s := by
  simp only [potential2304,numPotential2304,h2304,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_2304 : G1At 2304 := by
  have hh : ∀ a : Fin 12, h2304 a.val = colSize 2304 a.val := by decide
  have hg : g 2304 = 16 := by decide
  have cert : ColumnLowerCertificate 12 h2304 16 :=
    { potential := potential2304
      initial := initial2304
      step := by
        intro a ha s t hl
        exact steps2304 ⟨a,by omega⟩ s t hl
      terminal := terminal2304 }
  apply certificate_g1 (height := h2304) (w := 12) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_2304
end Erdos168G1.BaseCases
