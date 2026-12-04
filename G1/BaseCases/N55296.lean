import G1.BaseData.N55296
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial55296 : ∀ s : ColumnMask (h55296 0),
    potential55296 0 s ≤ maskCost s := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial55296
private theorem step55296_0 : ∀ s : ColumnMask (h55296 0),
    ∀ t : ColumnMask (h55296 1), ColumnLegal s t →
      potential55296 1 t ≤ potential55296 0 s + maskCost t := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step55296_0
private theorem step55296_1 : ∀ s : ColumnMask (h55296 1),
    ∀ t : ColumnMask (h55296 2), ColumnLegal s t →
      potential55296 2 t ≤ potential55296 1 s + maskCost t := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step55296_1
private theorem step55296_2 : ∀ s : ColumnMask (h55296 2),
    ∀ t : ColumnMask (h55296 3), ColumnLegal s t →
      potential55296 3 t ≤ potential55296 2 s + maskCost t := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step55296_2
private theorem step55296_3 : ∀ s : ColumnMask (h55296 3),
    ∀ t : ColumnMask (h55296 4), ColumnLegal s t →
      potential55296 4 t ≤ potential55296 3 s + maskCost t := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step55296_3
private theorem step55296_4 : ∀ s : ColumnMask (h55296 4),
    ∀ t : ColumnMask (h55296 5), ColumnLegal s t →
      potential55296 5 t ≤ potential55296 4 s + maskCost t := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step55296_4
private theorem step55296_5 : ∀ s : ColumnMask (h55296 5),
    ∀ t : ColumnMask (h55296 6), ColumnLegal s t →
      potential55296 6 t ≤ potential55296 5 s + maskCost t := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step55296_5
private theorem step55296_6 : ∀ s : ColumnMask (h55296 6),
    ∀ t : ColumnMask (h55296 7), ColumnLegal s t →
      potential55296 7 t ≤ potential55296 6 s + maskCost t := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step55296_6
private theorem step55296_7 : ∀ s : ColumnMask (h55296 7),
    ∀ t : ColumnMask (h55296 8), ColumnLegal s t →
      potential55296 8 t ≤ potential55296 7 s + maskCost t := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step55296_7
private theorem step55296_8 : ∀ s : ColumnMask (h55296 8),
    ∀ t : ColumnMask (h55296 9), ColumnLegal s t →
      potential55296 9 t ≤ potential55296 8 s + maskCost t := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step55296_8
private theorem step55296_9 : ∀ s : ColumnMask (h55296 9),
    ∀ t : ColumnMask (h55296 10), ColumnLegal s t →
      potential55296 10 t ≤ potential55296 9 s + maskCost t := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step55296_9
private theorem step55296_10 : ∀ s : ColumnMask (h55296 10),
    ∀ t : ColumnMask (h55296 11), ColumnLegal s t →
      potential55296 11 t ≤ potential55296 10 s + maskCost t := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step55296_10
private theorem step55296_11 : ∀ s : ColumnMask (h55296 11),
    ∀ t : ColumnMask (h55296 12), ColumnLegal s t →
      potential55296 12 t ≤ potential55296 11 s + maskCost t := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step55296_11
private theorem step55296_12 : ∀ s : ColumnMask (h55296 12),
    ∀ t : ColumnMask (h55296 13), ColumnLegal s t →
      potential55296 13 t ≤ potential55296 12 s + maskCost t := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step55296_12
private theorem step55296_13 : ∀ s : ColumnMask (h55296 13),
    ∀ t : ColumnMask (h55296 14), ColumnLegal s t →
      potential55296 14 t ≤ potential55296 13 s + maskCost t := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step55296_13
private theorem step55296_14 : ∀ s : ColumnMask (h55296 14),
    ∀ t : ColumnMask (h55296 15), ColumnLegal s t →
      potential55296 15 t ≤ potential55296 14 s + maskCost t := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step55296_14

private theorem steps55296 : ∀ a : Fin 15, ∀ s : ColumnMask (h55296 a.val),
    ∀ t : ColumnMask (h55296 (a.val+1)), ColumnLegal s t →
      potential55296 (a.val+1) t ≤ potential55296 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step55296_0
  · exact step55296_1
  · exact step55296_2
  · exact step55296_3
  · exact step55296_4
  · exact step55296_5
  · exact step55296_6
  · exact step55296_7
  · exact step55296_8
  · exact step55296_9
  · exact step55296_10
  · exact step55296_11
  · exact step55296_12
  · exact step55296_13
  · exact step55296_14

private theorem terminal55296 : ∀ s : ColumnMask (h55296 15),
    30 ≤ potential55296 15 s := by
  simp only [potential55296,numPotential55296,h55296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_55296 : G1At 55296 := by
  have hh : ∀ a : Fin 16, h55296 a.val = colSize 55296 a.val := by decide
  have hg : g 55296 = 30 := by decide
  have cert : ColumnLowerCertificate 16 h55296 30 :=
    { potential := potential55296
      initial := initial55296
      step := by
        intro a ha s t hl
        exact steps55296 ⟨a,by omega⟩ s t hl
      terminal := terminal55296 }
  apply certificate_g1 (height := h55296) (w := 16) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_55296
end Erdos168G1.BaseCases
