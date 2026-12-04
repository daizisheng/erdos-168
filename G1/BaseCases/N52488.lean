import G1.BaseData.N52488
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial52488 : ∀ s : ColumnMask (h52488 0),
    potential52488 0 s ≤ maskCost s := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial52488
private theorem step52488_0 : ∀ s : ColumnMask (h52488 0),
    ∀ t : ColumnMask (h52488 1), ColumnLegal s t →
      potential52488 1 t ≤ potential52488 0 s + maskCost t := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step52488_0
private theorem step52488_1 : ∀ s : ColumnMask (h52488 1),
    ∀ t : ColumnMask (h52488 2), ColumnLegal s t →
      potential52488 2 t ≤ potential52488 1 s + maskCost t := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step52488_1
private theorem step52488_2 : ∀ s : ColumnMask (h52488 2),
    ∀ t : ColumnMask (h52488 3), ColumnLegal s t →
      potential52488 3 t ≤ potential52488 2 s + maskCost t := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step52488_2
private theorem step52488_3 : ∀ s : ColumnMask (h52488 3),
    ∀ t : ColumnMask (h52488 4), ColumnLegal s t →
      potential52488 4 t ≤ potential52488 3 s + maskCost t := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step52488_3
private theorem step52488_4 : ∀ s : ColumnMask (h52488 4),
    ∀ t : ColumnMask (h52488 5), ColumnLegal s t →
      potential52488 5 t ≤ potential52488 4 s + maskCost t := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step52488_4
private theorem step52488_5 : ∀ s : ColumnMask (h52488 5),
    ∀ t : ColumnMask (h52488 6), ColumnLegal s t →
      potential52488 6 t ≤ potential52488 5 s + maskCost t := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step52488_5
private theorem step52488_6 : ∀ s : ColumnMask (h52488 6),
    ∀ t : ColumnMask (h52488 7), ColumnLegal s t →
      potential52488 7 t ≤ potential52488 6 s + maskCost t := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step52488_6
private theorem step52488_7 : ∀ s : ColumnMask (h52488 7),
    ∀ t : ColumnMask (h52488 8), ColumnLegal s t →
      potential52488 8 t ≤ potential52488 7 s + maskCost t := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step52488_7
private theorem step52488_8 : ∀ s : ColumnMask (h52488 8),
    ∀ t : ColumnMask (h52488 9), ColumnLegal s t →
      potential52488 9 t ≤ potential52488 8 s + maskCost t := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step52488_8
private theorem step52488_9 : ∀ s : ColumnMask (h52488 9),
    ∀ t : ColumnMask (h52488 10), ColumnLegal s t →
      potential52488 10 t ≤ potential52488 9 s + maskCost t := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step52488_9
private theorem step52488_10 : ∀ s : ColumnMask (h52488 10),
    ∀ t : ColumnMask (h52488 11), ColumnLegal s t →
      potential52488 11 t ≤ potential52488 10 s + maskCost t := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step52488_10
private theorem step52488_11 : ∀ s : ColumnMask (h52488 11),
    ∀ t : ColumnMask (h52488 12), ColumnLegal s t →
      potential52488 12 t ≤ potential52488 11 s + maskCost t := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step52488_11
private theorem step52488_12 : ∀ s : ColumnMask (h52488 12),
    ∀ t : ColumnMask (h52488 13), ColumnLegal s t →
      potential52488 13 t ≤ potential52488 12 s + maskCost t := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step52488_12
private theorem step52488_13 : ∀ s : ColumnMask (h52488 13),
    ∀ t : ColumnMask (h52488 14), ColumnLegal s t →
      potential52488 14 t ≤ potential52488 13 s + maskCost t := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step52488_13
private theorem step52488_14 : ∀ s : ColumnMask (h52488 14),
    ∀ t : ColumnMask (h52488 15), ColumnLegal s t →
      potential52488 15 t ≤ potential52488 14 s + maskCost t := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step52488_14

private theorem steps52488 : ∀ a : Fin 15, ∀ s : ColumnMask (h52488 a.val),
    ∀ t : ColumnMask (h52488 (a.val+1)), ColumnLegal s t →
      potential52488 (a.val+1) t ≤ potential52488 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step52488_0
  · exact step52488_1
  · exact step52488_2
  · exact step52488_3
  · exact step52488_4
  · exact step52488_5
  · exact step52488_6
  · exact step52488_7
  · exact step52488_8
  · exact step52488_9
  · exact step52488_10
  · exact step52488_11
  · exact step52488_12
  · exact step52488_13
  · exact step52488_14

private theorem terminal52488 : ∀ s : ColumnMask (h52488 15),
    29 ≤ potential52488 15 s := by
  simp only [potential52488,numPotential52488,h52488,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_52488 : G1At 52488 := by
  have hh : ∀ a : Fin 16, h52488 a.val = colSize 52488 a.val := by decide
  have hg : g 52488 = 29 := by decide
  have cert : ColumnLowerCertificate 16 h52488 29 :=
    { potential := potential52488
      initial := initial52488
      step := by
        intro a ha s t hl
        exact steps52488 ⟨a,by omega⟩ s t hl
      terminal := terminal52488 }
  apply certificate_g1 (height := h52488) (w := 16) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_52488
end Erdos168G1.BaseCases
