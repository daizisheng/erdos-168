import G1.BaseData.N19683
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial19683 : ∀ s : ColumnMask (h19683 0),
    potential19683 0 s ≤ maskCost s := by
  simp only [potential19683,numPotential19683,h19683,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial19683
private theorem step19683_0 : ∀ s : ColumnMask (h19683 0),
    ∀ t : ColumnMask (h19683 1), ColumnLegal s t →
      potential19683 1 t ≤ potential19683 0 s + maskCost t := by
  simp only [potential19683,numPotential19683,h19683,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step19683_0
private theorem step19683_1 : ∀ s : ColumnMask (h19683 1),
    ∀ t : ColumnMask (h19683 2), ColumnLegal s t →
      potential19683 2 t ≤ potential19683 1 s + maskCost t := by
  simp only [potential19683,numPotential19683,h19683,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step19683_1
private theorem step19683_2 : ∀ s : ColumnMask (h19683 2),
    ∀ t : ColumnMask (h19683 3), ColumnLegal s t →
      potential19683 3 t ≤ potential19683 2 s + maskCost t := by
  simp only [potential19683,numPotential19683,h19683,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step19683_2
private theorem step19683_3 : ∀ s : ColumnMask (h19683 3),
    ∀ t : ColumnMask (h19683 4), ColumnLegal s t →
      potential19683 4 t ≤ potential19683 3 s + maskCost t := by
  simp only [potential19683,numPotential19683,h19683,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step19683_3
private theorem step19683_4 : ∀ s : ColumnMask (h19683 4),
    ∀ t : ColumnMask (h19683 5), ColumnLegal s t →
      potential19683 5 t ≤ potential19683 4 s + maskCost t := by
  simp only [potential19683,numPotential19683,h19683,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step19683_4
private theorem step19683_5 : ∀ s : ColumnMask (h19683 5),
    ∀ t : ColumnMask (h19683 6), ColumnLegal s t →
      potential19683 6 t ≤ potential19683 5 s + maskCost t := by
  simp only [potential19683,numPotential19683,h19683,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step19683_5
private theorem step19683_6 : ∀ s : ColumnMask (h19683 6),
    ∀ t : ColumnMask (h19683 7), ColumnLegal s t →
      potential19683 7 t ≤ potential19683 6 s + maskCost t := by
  simp only [potential19683,numPotential19683,h19683,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step19683_6
private theorem step19683_7 : ∀ s : ColumnMask (h19683 7),
    ∀ t : ColumnMask (h19683 8), ColumnLegal s t →
      potential19683 8 t ≤ potential19683 7 s + maskCost t := by
  simp only [potential19683,numPotential19683,h19683,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step19683_7
private theorem step19683_8 : ∀ s : ColumnMask (h19683 8),
    ∀ t : ColumnMask (h19683 9), ColumnLegal s t →
      potential19683 9 t ≤ potential19683 8 s + maskCost t := by
  simp only [potential19683,numPotential19683,h19683,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step19683_8
private theorem step19683_9 : ∀ s : ColumnMask (h19683 9),
    ∀ t : ColumnMask (h19683 10), ColumnLegal s t →
      potential19683 10 t ≤ potential19683 9 s + maskCost t := by
  simp only [potential19683,numPotential19683,h19683,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step19683_9
private theorem step19683_10 : ∀ s : ColumnMask (h19683 10),
    ∀ t : ColumnMask (h19683 11), ColumnLegal s t →
      potential19683 11 t ≤ potential19683 10 s + maskCost t := by
  simp only [potential19683,numPotential19683,h19683,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step19683_10
private theorem step19683_11 : ∀ s : ColumnMask (h19683 11),
    ∀ t : ColumnMask (h19683 12), ColumnLegal s t →
      potential19683 12 t ≤ potential19683 11 s + maskCost t := by
  simp only [potential19683,numPotential19683,h19683,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step19683_11
private theorem step19683_12 : ∀ s : ColumnMask (h19683 12),
    ∀ t : ColumnMask (h19683 13), ColumnLegal s t →
      potential19683 13 t ≤ potential19683 12 s + maskCost t := by
  simp only [potential19683,numPotential19683,h19683,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step19683_12
private theorem step19683_13 : ∀ s : ColumnMask (h19683 13),
    ∀ t : ColumnMask (h19683 14), ColumnLegal s t →
      potential19683 14 t ≤ potential19683 13 s + maskCost t := by
  simp only [potential19683,numPotential19683,h19683,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step19683_13

private theorem steps19683 : ∀ a : Fin 14, ∀ s : ColumnMask (h19683 a.val),
    ∀ t : ColumnMask (h19683 (a.val+1)), ColumnLegal s t →
      potential19683 (a.val+1) t ≤ potential19683 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step19683_0
  · exact step19683_1
  · exact step19683_2
  · exact step19683_3
  · exact step19683_4
  · exact step19683_5
  · exact step19683_6
  · exact step19683_7
  · exact step19683_8
  · exact step19683_9
  · exact step19683_10
  · exact step19683_11
  · exact step19683_12
  · exact step19683_13

private theorem terminal19683 : ∀ s : ColumnMask (h19683 14),
    25 ≤ potential19683 14 s := by
  simp only [potential19683,numPotential19683,h19683,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_19683 : G1At 19683 := by
  have hh : ∀ a : Fin 15, h19683 a.val = colSize 19683 a.val := by decide
  have hg : g 19683 = 25 := by decide
  have cert : ColumnLowerCertificate 15 h19683 25 :=
    { potential := potential19683
      initial := initial19683
      step := by
        intro a ha s t hl
        exact steps19683 ⟨a,by omega⟩ s t hl
      terminal := terminal19683 }
  apply certificate_g1 (height := h19683) (w := 15) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_19683
end Erdos168G1.BaseCases
