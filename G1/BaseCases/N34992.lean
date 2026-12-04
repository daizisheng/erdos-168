import G1.BaseData.N34992
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial34992 : ∀ s : ColumnMask (h34992 0),
    potential34992 0 s ≤ maskCost s := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial34992
private theorem step34992_0 : ∀ s : ColumnMask (h34992 0),
    ∀ t : ColumnMask (h34992 1), ColumnLegal s t →
      potential34992 1 t ≤ potential34992 0 s + maskCost t := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step34992_0
private theorem step34992_1 : ∀ s : ColumnMask (h34992 1),
    ∀ t : ColumnMask (h34992 2), ColumnLegal s t →
      potential34992 2 t ≤ potential34992 1 s + maskCost t := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step34992_1
private theorem step34992_2 : ∀ s : ColumnMask (h34992 2),
    ∀ t : ColumnMask (h34992 3), ColumnLegal s t →
      potential34992 3 t ≤ potential34992 2 s + maskCost t := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step34992_2
private theorem step34992_3 : ∀ s : ColumnMask (h34992 3),
    ∀ t : ColumnMask (h34992 4), ColumnLegal s t →
      potential34992 4 t ≤ potential34992 3 s + maskCost t := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step34992_3
private theorem step34992_4 : ∀ s : ColumnMask (h34992 4),
    ∀ t : ColumnMask (h34992 5), ColumnLegal s t →
      potential34992 5 t ≤ potential34992 4 s + maskCost t := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step34992_4
private theorem step34992_5 : ∀ s : ColumnMask (h34992 5),
    ∀ t : ColumnMask (h34992 6), ColumnLegal s t →
      potential34992 6 t ≤ potential34992 5 s + maskCost t := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step34992_5
private theorem step34992_6 : ∀ s : ColumnMask (h34992 6),
    ∀ t : ColumnMask (h34992 7), ColumnLegal s t →
      potential34992 7 t ≤ potential34992 6 s + maskCost t := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step34992_6
private theorem step34992_7 : ∀ s : ColumnMask (h34992 7),
    ∀ t : ColumnMask (h34992 8), ColumnLegal s t →
      potential34992 8 t ≤ potential34992 7 s + maskCost t := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step34992_7
private theorem step34992_8 : ∀ s : ColumnMask (h34992 8),
    ∀ t : ColumnMask (h34992 9), ColumnLegal s t →
      potential34992 9 t ≤ potential34992 8 s + maskCost t := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step34992_8
private theorem step34992_9 : ∀ s : ColumnMask (h34992 9),
    ∀ t : ColumnMask (h34992 10), ColumnLegal s t →
      potential34992 10 t ≤ potential34992 9 s + maskCost t := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step34992_9
private theorem step34992_10 : ∀ s : ColumnMask (h34992 10),
    ∀ t : ColumnMask (h34992 11), ColumnLegal s t →
      potential34992 11 t ≤ potential34992 10 s + maskCost t := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step34992_10
private theorem step34992_11 : ∀ s : ColumnMask (h34992 11),
    ∀ t : ColumnMask (h34992 12), ColumnLegal s t →
      potential34992 12 t ≤ potential34992 11 s + maskCost t := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step34992_11
private theorem step34992_12 : ∀ s : ColumnMask (h34992 12),
    ∀ t : ColumnMask (h34992 13), ColumnLegal s t →
      potential34992 13 t ≤ potential34992 12 s + maskCost t := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step34992_12
private theorem step34992_13 : ∀ s : ColumnMask (h34992 13),
    ∀ t : ColumnMask (h34992 14), ColumnLegal s t →
      potential34992 14 t ≤ potential34992 13 s + maskCost t := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step34992_13
private theorem step34992_14 : ∀ s : ColumnMask (h34992 14),
    ∀ t : ColumnMask (h34992 15), ColumnLegal s t →
      potential34992 15 t ≤ potential34992 14 s + maskCost t := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step34992_14

private theorem steps34992 : ∀ a : Fin 15, ∀ s : ColumnMask (h34992 a.val),
    ∀ t : ColumnMask (h34992 (a.val+1)), ColumnLegal s t →
      potential34992 (a.val+1) t ≤ potential34992 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step34992_0
  · exact step34992_1
  · exact step34992_2
  · exact step34992_3
  · exact step34992_4
  · exact step34992_5
  · exact step34992_6
  · exact step34992_7
  · exact step34992_8
  · exact step34992_9
  · exact step34992_10
  · exact step34992_11
  · exact step34992_12
  · exact step34992_13
  · exact step34992_14

private theorem terminal34992 : ∀ s : ColumnMask (h34992 15),
    27 ≤ potential34992 15 s := by
  simp only [potential34992,numPotential34992,h34992,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_34992 : G1At 34992 := by
  have hh : ∀ a : Fin 16, h34992 a.val = colSize 34992 a.val := by decide
  have hg : g 34992 = 27 := by decide
  have cert : ColumnLowerCertificate 16 h34992 27 :=
    { potential := potential34992
      initial := initial34992
      step := by
        intro a ha s t hl
        exact steps34992 ⟨a,by omega⟩ s t hl
      terminal := terminal34992 }
  apply certificate_g1 (height := h34992) (w := 16) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_34992
end Erdos168G1.BaseCases
