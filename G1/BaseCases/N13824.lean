import G1.BaseData.N13824
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial13824 : ∀ s : ColumnMask (h13824 0),
    potential13824 0 s ≤ maskCost s := by
  simp only [potential13824,numPotential13824,h13824,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial13824
private theorem step13824_0 : ∀ s : ColumnMask (h13824 0),
    ∀ t : ColumnMask (h13824 1), ColumnLegal s t →
      potential13824 1 t ≤ potential13824 0 s + maskCost t := by
  simp only [potential13824,numPotential13824,h13824,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13824_0
private theorem step13824_1 : ∀ s : ColumnMask (h13824 1),
    ∀ t : ColumnMask (h13824 2), ColumnLegal s t →
      potential13824 2 t ≤ potential13824 1 s + maskCost t := by
  simp only [potential13824,numPotential13824,h13824,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13824_1
private theorem step13824_2 : ∀ s : ColumnMask (h13824 2),
    ∀ t : ColumnMask (h13824 3), ColumnLegal s t →
      potential13824 3 t ≤ potential13824 2 s + maskCost t := by
  simp only [potential13824,numPotential13824,h13824,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13824_2
private theorem step13824_3 : ∀ s : ColumnMask (h13824 3),
    ∀ t : ColumnMask (h13824 4), ColumnLegal s t →
      potential13824 4 t ≤ potential13824 3 s + maskCost t := by
  simp only [potential13824,numPotential13824,h13824,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13824_3
private theorem step13824_4 : ∀ s : ColumnMask (h13824 4),
    ∀ t : ColumnMask (h13824 5), ColumnLegal s t →
      potential13824 5 t ≤ potential13824 4 s + maskCost t := by
  simp only [potential13824,numPotential13824,h13824,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13824_4
private theorem step13824_5 : ∀ s : ColumnMask (h13824 5),
    ∀ t : ColumnMask (h13824 6), ColumnLegal s t →
      potential13824 6 t ≤ potential13824 5 s + maskCost t := by
  simp only [potential13824,numPotential13824,h13824,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13824_5
private theorem step13824_6 : ∀ s : ColumnMask (h13824 6),
    ∀ t : ColumnMask (h13824 7), ColumnLegal s t →
      potential13824 7 t ≤ potential13824 6 s + maskCost t := by
  simp only [potential13824,numPotential13824,h13824,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13824_6
private theorem step13824_7 : ∀ s : ColumnMask (h13824 7),
    ∀ t : ColumnMask (h13824 8), ColumnLegal s t →
      potential13824 8 t ≤ potential13824 7 s + maskCost t := by
  simp only [potential13824,numPotential13824,h13824,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13824_7
private theorem step13824_8 : ∀ s : ColumnMask (h13824 8),
    ∀ t : ColumnMask (h13824 9), ColumnLegal s t →
      potential13824 9 t ≤ potential13824 8 s + maskCost t := by
  simp only [potential13824,numPotential13824,h13824,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13824_8
private theorem step13824_9 : ∀ s : ColumnMask (h13824 9),
    ∀ t : ColumnMask (h13824 10), ColumnLegal s t →
      potential13824 10 t ≤ potential13824 9 s + maskCost t := by
  simp only [potential13824,numPotential13824,h13824,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13824_9
private theorem step13824_10 : ∀ s : ColumnMask (h13824 10),
    ∀ t : ColumnMask (h13824 11), ColumnLegal s t →
      potential13824 11 t ≤ potential13824 10 s + maskCost t := by
  simp only [potential13824,numPotential13824,h13824,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13824_10
private theorem step13824_11 : ∀ s : ColumnMask (h13824 11),
    ∀ t : ColumnMask (h13824 12), ColumnLegal s t →
      potential13824 12 t ≤ potential13824 11 s + maskCost t := by
  simp only [potential13824,numPotential13824,h13824,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13824_11
private theorem step13824_12 : ∀ s : ColumnMask (h13824 12),
    ∀ t : ColumnMask (h13824 13), ColumnLegal s t →
      potential13824 13 t ≤ potential13824 12 s + maskCost t := by
  simp only [potential13824,numPotential13824,h13824,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step13824_12

private theorem steps13824 : ∀ a : Fin 13, ∀ s : ColumnMask (h13824 a.val),
    ∀ t : ColumnMask (h13824 (a.val+1)), ColumnLegal s t →
      potential13824 (a.val+1) t ≤ potential13824 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step13824_0
  · exact step13824_1
  · exact step13824_2
  · exact step13824_3
  · exact step13824_4
  · exact step13824_5
  · exact step13824_6
  · exact step13824_7
  · exact step13824_8
  · exact step13824_9
  · exact step13824_10
  · exact step13824_11
  · exact step13824_12

private theorem terminal13824 : ∀ s : ColumnMask (h13824 13),
    24 ≤ potential13824 13 s := by
  simp only [potential13824,numPotential13824,h13824,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_13824 : G1At 13824 := by
  have hh : ∀ a : Fin 14, h13824 a.val = colSize 13824 a.val := by decide
  have hg : g 13824 = 24 := by decide
  have cert : ColumnLowerCertificate 14 h13824 24 :=
    { potential := potential13824
      initial := initial13824
      step := by
        intro a ha s t hl
        exact steps13824 ⟨a,by omega⟩ s t hl
      terminal := terminal13824 }
  apply certificate_g1 (height := h13824) (w := 14) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_13824
end Erdos168G1.BaseCases
