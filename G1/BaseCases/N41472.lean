import G1.BaseData.N41472
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial41472 : ∀ s : ColumnMask (h41472 0),
    potential41472 0 s ≤ maskCost s := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial41472
private theorem step41472_0 : ∀ s : ColumnMask (h41472 0),
    ∀ t : ColumnMask (h41472 1), ColumnLegal s t →
      potential41472 1 t ≤ potential41472 0 s + maskCost t := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step41472_0
private theorem step41472_1 : ∀ s : ColumnMask (h41472 1),
    ∀ t : ColumnMask (h41472 2), ColumnLegal s t →
      potential41472 2 t ≤ potential41472 1 s + maskCost t := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step41472_1
private theorem step41472_2 : ∀ s : ColumnMask (h41472 2),
    ∀ t : ColumnMask (h41472 3), ColumnLegal s t →
      potential41472 3 t ≤ potential41472 2 s + maskCost t := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step41472_2
private theorem step41472_3 : ∀ s : ColumnMask (h41472 3),
    ∀ t : ColumnMask (h41472 4), ColumnLegal s t →
      potential41472 4 t ≤ potential41472 3 s + maskCost t := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step41472_3
private theorem step41472_4 : ∀ s : ColumnMask (h41472 4),
    ∀ t : ColumnMask (h41472 5), ColumnLegal s t →
      potential41472 5 t ≤ potential41472 4 s + maskCost t := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step41472_4
private theorem step41472_5 : ∀ s : ColumnMask (h41472 5),
    ∀ t : ColumnMask (h41472 6), ColumnLegal s t →
      potential41472 6 t ≤ potential41472 5 s + maskCost t := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step41472_5
private theorem step41472_6 : ∀ s : ColumnMask (h41472 6),
    ∀ t : ColumnMask (h41472 7), ColumnLegal s t →
      potential41472 7 t ≤ potential41472 6 s + maskCost t := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step41472_6
private theorem step41472_7 : ∀ s : ColumnMask (h41472 7),
    ∀ t : ColumnMask (h41472 8), ColumnLegal s t →
      potential41472 8 t ≤ potential41472 7 s + maskCost t := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step41472_7
private theorem step41472_8 : ∀ s : ColumnMask (h41472 8),
    ∀ t : ColumnMask (h41472 9), ColumnLegal s t →
      potential41472 9 t ≤ potential41472 8 s + maskCost t := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step41472_8
private theorem step41472_9 : ∀ s : ColumnMask (h41472 9),
    ∀ t : ColumnMask (h41472 10), ColumnLegal s t →
      potential41472 10 t ≤ potential41472 9 s + maskCost t := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step41472_9
private theorem step41472_10 : ∀ s : ColumnMask (h41472 10),
    ∀ t : ColumnMask (h41472 11), ColumnLegal s t →
      potential41472 11 t ≤ potential41472 10 s + maskCost t := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step41472_10
private theorem step41472_11 : ∀ s : ColumnMask (h41472 11),
    ∀ t : ColumnMask (h41472 12), ColumnLegal s t →
      potential41472 12 t ≤ potential41472 11 s + maskCost t := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step41472_11
private theorem step41472_12 : ∀ s : ColumnMask (h41472 12),
    ∀ t : ColumnMask (h41472 13), ColumnLegal s t →
      potential41472 13 t ≤ potential41472 12 s + maskCost t := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step41472_12
private theorem step41472_13 : ∀ s : ColumnMask (h41472 13),
    ∀ t : ColumnMask (h41472 14), ColumnLegal s t →
      potential41472 14 t ≤ potential41472 13 s + maskCost t := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step41472_13
private theorem step41472_14 : ∀ s : ColumnMask (h41472 14),
    ∀ t : ColumnMask (h41472 15), ColumnLegal s t →
      potential41472 15 t ≤ potential41472 14 s + maskCost t := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step41472_14

private theorem steps41472 : ∀ a : Fin 15, ∀ s : ColumnMask (h41472 a.val),
    ∀ t : ColumnMask (h41472 (a.val+1)), ColumnLegal s t →
      potential41472 (a.val+1) t ≤ potential41472 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step41472_0
  · exact step41472_1
  · exact step41472_2
  · exact step41472_3
  · exact step41472_4
  · exact step41472_5
  · exact step41472_6
  · exact step41472_7
  · exact step41472_8
  · exact step41472_9
  · exact step41472_10
  · exact step41472_11
  · exact step41472_12
  · exact step41472_13
  · exact step41472_14

private theorem terminal41472 : ∀ s : ColumnMask (h41472 15),
    29 ≤ potential41472 15 s := by
  simp only [potential41472,numPotential41472,h41472,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_41472 : G1At 41472 := by
  have hh : ∀ a : Fin 16, h41472 a.val = colSize 41472 a.val := by decide
  have hg : g 41472 = 29 := by decide
  have cert : ColumnLowerCertificate 16 h41472 29 :=
    { potential := potential41472
      initial := initial41472
      step := by
        intro a ha s t hl
        exact steps41472 ⟨a,by omega⟩ s t hl
      terminal := terminal41472 }
  apply certificate_g1 (height := h41472) (w := 16) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_41472
end Erdos168G1.BaseCases
