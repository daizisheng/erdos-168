import G1.BaseData.N2916
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial2916 : ∀ s : ColumnMask (h2916 0),
    potential2916 0 s ≤ maskCost s := by
  simp only [potential2916,numPotential2916,h2916,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial2916
private theorem step2916_0 : ∀ s : ColumnMask (h2916 0),
    ∀ t : ColumnMask (h2916 1), ColumnLegal s t →
      potential2916 1 t ≤ potential2916 0 s + maskCost t := by
  simp only [potential2916,numPotential2916,h2916,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2916_0
private theorem step2916_1 : ∀ s : ColumnMask (h2916 1),
    ∀ t : ColumnMask (h2916 2), ColumnLegal s t →
      potential2916 2 t ≤ potential2916 1 s + maskCost t := by
  simp only [potential2916,numPotential2916,h2916,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2916_1
private theorem step2916_2 : ∀ s : ColumnMask (h2916 2),
    ∀ t : ColumnMask (h2916 3), ColumnLegal s t →
      potential2916 3 t ≤ potential2916 2 s + maskCost t := by
  simp only [potential2916,numPotential2916,h2916,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2916_2
private theorem step2916_3 : ∀ s : ColumnMask (h2916 3),
    ∀ t : ColumnMask (h2916 4), ColumnLegal s t →
      potential2916 4 t ≤ potential2916 3 s + maskCost t := by
  simp only [potential2916,numPotential2916,h2916,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2916_3
private theorem step2916_4 : ∀ s : ColumnMask (h2916 4),
    ∀ t : ColumnMask (h2916 5), ColumnLegal s t →
      potential2916 5 t ≤ potential2916 4 s + maskCost t := by
  simp only [potential2916,numPotential2916,h2916,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2916_4
private theorem step2916_5 : ∀ s : ColumnMask (h2916 5),
    ∀ t : ColumnMask (h2916 6), ColumnLegal s t →
      potential2916 6 t ≤ potential2916 5 s + maskCost t := by
  simp only [potential2916,numPotential2916,h2916,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2916_5
private theorem step2916_6 : ∀ s : ColumnMask (h2916 6),
    ∀ t : ColumnMask (h2916 7), ColumnLegal s t →
      potential2916 7 t ≤ potential2916 6 s + maskCost t := by
  simp only [potential2916,numPotential2916,h2916,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2916_6
private theorem step2916_7 : ∀ s : ColumnMask (h2916 7),
    ∀ t : ColumnMask (h2916 8), ColumnLegal s t →
      potential2916 8 t ≤ potential2916 7 s + maskCost t := by
  simp only [potential2916,numPotential2916,h2916,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2916_7
private theorem step2916_8 : ∀ s : ColumnMask (h2916 8),
    ∀ t : ColumnMask (h2916 9), ColumnLegal s t →
      potential2916 9 t ≤ potential2916 8 s + maskCost t := by
  simp only [potential2916,numPotential2916,h2916,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2916_8
private theorem step2916_9 : ∀ s : ColumnMask (h2916 9),
    ∀ t : ColumnMask (h2916 10), ColumnLegal s t →
      potential2916 10 t ≤ potential2916 9 s + maskCost t := by
  simp only [potential2916,numPotential2916,h2916,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2916_9
private theorem step2916_10 : ∀ s : ColumnMask (h2916 10),
    ∀ t : ColumnMask (h2916 11), ColumnLegal s t →
      potential2916 11 t ≤ potential2916 10 s + maskCost t := by
  simp only [potential2916,numPotential2916,h2916,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step2916_10

private theorem steps2916 : ∀ a : Fin 11, ∀ s : ColumnMask (h2916 a.val),
    ∀ t : ColumnMask (h2916 (a.val+1)), ColumnLegal s t →
      potential2916 (a.val+1) t ≤ potential2916 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step2916_0
  · exact step2916_1
  · exact step2916_2
  · exact step2916_3
  · exact step2916_4
  · exact step2916_5
  · exact step2916_6
  · exact step2916_7
  · exact step2916_8
  · exact step2916_9
  · exact step2916_10

private theorem terminal2916 : ∀ s : ColumnMask (h2916 11),
    17 ≤ potential2916 11 s := by
  simp only [potential2916,numPotential2916,h2916,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_2916 : G1At 2916 := by
  have hh : ∀ a : Fin 12, h2916 a.val = colSize 2916 a.val := by decide
  have hg : g 2916 = 17 := by decide
  have cert : ColumnLowerCertificate 12 h2916 17 :=
    { potential := potential2916
      initial := initial2916
      step := by
        intro a ha s t hl
        exact steps2916 ⟨a,by omega⟩ s t hl
      terminal := terminal2916 }
  apply certificate_g1 (height := h2916) (w := 12) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_2916
end Erdos168G1.BaseCases
