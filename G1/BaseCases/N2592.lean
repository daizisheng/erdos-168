import G1.BaseData.N2592
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial2592 : ∀ s : ColumnMask (h2592 0),
    potential2592 0 s ≤ maskCost s := by
  simp only [potential2592,numPotential2592,h2592,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial2592
private theorem step2592_0 : ∀ s : ColumnMask (h2592 0),
    ∀ t : ColumnMask (h2592 1), ColumnLegal s t →
      potential2592 1 t ≤ potential2592 0 s + maskCost t := by
  simp only [potential2592,numPotential2592,h2592,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2592_0
private theorem step2592_1 : ∀ s : ColumnMask (h2592 1),
    ∀ t : ColumnMask (h2592 2), ColumnLegal s t →
      potential2592 2 t ≤ potential2592 1 s + maskCost t := by
  simp only [potential2592,numPotential2592,h2592,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2592_1
private theorem step2592_2 : ∀ s : ColumnMask (h2592 2),
    ∀ t : ColumnMask (h2592 3), ColumnLegal s t →
      potential2592 3 t ≤ potential2592 2 s + maskCost t := by
  simp only [potential2592,numPotential2592,h2592,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2592_2
private theorem step2592_3 : ∀ s : ColumnMask (h2592 3),
    ∀ t : ColumnMask (h2592 4), ColumnLegal s t →
      potential2592 4 t ≤ potential2592 3 s + maskCost t := by
  simp only [potential2592,numPotential2592,h2592,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2592_3
private theorem step2592_4 : ∀ s : ColumnMask (h2592 4),
    ∀ t : ColumnMask (h2592 5), ColumnLegal s t →
      potential2592 5 t ≤ potential2592 4 s + maskCost t := by
  simp only [potential2592,numPotential2592,h2592,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2592_4
private theorem step2592_5 : ∀ s : ColumnMask (h2592 5),
    ∀ t : ColumnMask (h2592 6), ColumnLegal s t →
      potential2592 6 t ≤ potential2592 5 s + maskCost t := by
  simp only [potential2592,numPotential2592,h2592,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2592_5
private theorem step2592_6 : ∀ s : ColumnMask (h2592 6),
    ∀ t : ColumnMask (h2592 7), ColumnLegal s t →
      potential2592 7 t ≤ potential2592 6 s + maskCost t := by
  simp only [potential2592,numPotential2592,h2592,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2592_6
private theorem step2592_7 : ∀ s : ColumnMask (h2592 7),
    ∀ t : ColumnMask (h2592 8), ColumnLegal s t →
      potential2592 8 t ≤ potential2592 7 s + maskCost t := by
  simp only [potential2592,numPotential2592,h2592,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2592_7
private theorem step2592_8 : ∀ s : ColumnMask (h2592 8),
    ∀ t : ColumnMask (h2592 9), ColumnLegal s t →
      potential2592 9 t ≤ potential2592 8 s + maskCost t := by
  simp only [potential2592,numPotential2592,h2592,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2592_8
private theorem step2592_9 : ∀ s : ColumnMask (h2592 9),
    ∀ t : ColumnMask (h2592 10), ColumnLegal s t →
      potential2592 10 t ≤ potential2592 9 s + maskCost t := by
  simp only [potential2592,numPotential2592,h2592,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2592_9
private theorem step2592_10 : ∀ s : ColumnMask (h2592 10),
    ∀ t : ColumnMask (h2592 11), ColumnLegal s t →
      potential2592 11 t ≤ potential2592 10 s + maskCost t := by
  simp only [potential2592,numPotential2592,h2592,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2592_10

private theorem steps2592 : ∀ a : Fin 11, ∀ s : ColumnMask (h2592 a.val),
    ∀ t : ColumnMask (h2592 (a.val+1)), ColumnLegal s t →
      potential2592 (a.val+1) t ≤ potential2592 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step2592_0
  · exact step2592_1
  · exact step2592_2
  · exact step2592_3
  · exact step2592_4
  · exact step2592_5
  · exact step2592_6
  · exact step2592_7
  · exact step2592_8
  · exact step2592_9
  · exact step2592_10

private theorem terminal2592 : ∀ s : ColumnMask (h2592 11),
    16 ≤ potential2592 11 s := by
  simp only [potential2592,numPotential2592,h2592,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_2592 : G1At 2592 := by
  have hh : ∀ a : Fin 12, h2592 a.val = colSize 2592 a.val := by decide
  have hg : g 2592 = 16 := by decide
  have cert : ColumnLowerCertificate 12 h2592 16 :=
    { potential := potential2592
      initial := initial2592
      step := by
        intro a ha s t hl
        exact steps2592 ⟨a,by omega⟩ s t hl
      terminal := terminal2592 }
  apply certificate_g1 (height := h2592) (w := 12) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_2592
end Erdos168G1.BaseCases
