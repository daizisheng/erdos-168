import G1.BaseData.N13122
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial13122 : ∀ s : ColumnMask (h13122 0),
    potential13122 0 s ≤ maskCost s := by
  simp only [potential13122,numPotential13122,h13122,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial13122
private theorem step13122_0 : ∀ s : ColumnMask (h13122 0),
    ∀ t : ColumnMask (h13122 1), ColumnLegal s t →
      potential13122 1 t ≤ potential13122 0 s + maskCost t := by
  simp only [potential13122,numPotential13122,h13122,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13122_0
private theorem step13122_1 : ∀ s : ColumnMask (h13122 1),
    ∀ t : ColumnMask (h13122 2), ColumnLegal s t →
      potential13122 2 t ≤ potential13122 1 s + maskCost t := by
  simp only [potential13122,numPotential13122,h13122,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13122_1
private theorem step13122_2 : ∀ s : ColumnMask (h13122 2),
    ∀ t : ColumnMask (h13122 3), ColumnLegal s t →
      potential13122 3 t ≤ potential13122 2 s + maskCost t := by
  simp only [potential13122,numPotential13122,h13122,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13122_2
private theorem step13122_3 : ∀ s : ColumnMask (h13122 3),
    ∀ t : ColumnMask (h13122 4), ColumnLegal s t →
      potential13122 4 t ≤ potential13122 3 s + maskCost t := by
  simp only [potential13122,numPotential13122,h13122,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13122_3
private theorem step13122_4 : ∀ s : ColumnMask (h13122 4),
    ∀ t : ColumnMask (h13122 5), ColumnLegal s t →
      potential13122 5 t ≤ potential13122 4 s + maskCost t := by
  simp only [potential13122,numPotential13122,h13122,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13122_4
private theorem step13122_5 : ∀ s : ColumnMask (h13122 5),
    ∀ t : ColumnMask (h13122 6), ColumnLegal s t →
      potential13122 6 t ≤ potential13122 5 s + maskCost t := by
  simp only [potential13122,numPotential13122,h13122,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13122_5
private theorem step13122_6 : ∀ s : ColumnMask (h13122 6),
    ∀ t : ColumnMask (h13122 7), ColumnLegal s t →
      potential13122 7 t ≤ potential13122 6 s + maskCost t := by
  simp only [potential13122,numPotential13122,h13122,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13122_6
private theorem step13122_7 : ∀ s : ColumnMask (h13122 7),
    ∀ t : ColumnMask (h13122 8), ColumnLegal s t →
      potential13122 8 t ≤ potential13122 7 s + maskCost t := by
  simp only [potential13122,numPotential13122,h13122,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13122_7
private theorem step13122_8 : ∀ s : ColumnMask (h13122 8),
    ∀ t : ColumnMask (h13122 9), ColumnLegal s t →
      potential13122 9 t ≤ potential13122 8 s + maskCost t := by
  simp only [potential13122,numPotential13122,h13122,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13122_8
private theorem step13122_9 : ∀ s : ColumnMask (h13122 9),
    ∀ t : ColumnMask (h13122 10), ColumnLegal s t →
      potential13122 10 t ≤ potential13122 9 s + maskCost t := by
  simp only [potential13122,numPotential13122,h13122,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13122_9
private theorem step13122_10 : ∀ s : ColumnMask (h13122 10),
    ∀ t : ColumnMask (h13122 11), ColumnLegal s t →
      potential13122 11 t ≤ potential13122 10 s + maskCost t := by
  simp only [potential13122,numPotential13122,h13122,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13122_10
private theorem step13122_11 : ∀ s : ColumnMask (h13122 11),
    ∀ t : ColumnMask (h13122 12), ColumnLegal s t →
      potential13122 12 t ≤ potential13122 11 s + maskCost t := by
  simp only [potential13122,numPotential13122,h13122,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13122_11
private theorem step13122_12 : ∀ s : ColumnMask (h13122 12),
    ∀ t : ColumnMask (h13122 13), ColumnLegal s t →
      potential13122 13 t ≤ potential13122 12 s + maskCost t := by
  simp only [potential13122,numPotential13122,h13122,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13122_12

private theorem steps13122 : ∀ a : Fin 13, ∀ s : ColumnMask (h13122 a.val),
    ∀ t : ColumnMask (h13122 (a.val+1)), ColumnLegal s t →
      potential13122 (a.val+1) t ≤ potential13122 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step13122_0
  · exact step13122_1
  · exact step13122_2
  · exact step13122_3
  · exact step13122_4
  · exact step13122_5
  · exact step13122_6
  · exact step13122_7
  · exact step13122_8
  · exact step13122_9
  · exact step13122_10
  · exact step13122_11
  · exact step13122_12

private theorem terminal13122 : ∀ s : ColumnMask (h13122 13),
    23 ≤ potential13122 13 s := by
  simp only [potential13122,numPotential13122,h13122,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_13122 : G1At 13122 := by
  have hh : ∀ a : Fin 14, h13122 a.val = colSize 13122 a.val := by decide
  have hg : g 13122 = 23 := by decide
  have cert : ColumnLowerCertificate 14 h13122 23 :=
    { potential := potential13122
      initial := initial13122
      step := by
        intro a ha s t hl
        exact steps13122 ⟨a,by omega⟩ s t hl
      terminal := terminal13122 }
  apply certificate_g1 (height := h13122) (w := 14) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_13122
end Erdos168G1.BaseCases
