import G1.BaseData.N39366
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial39366 : ∀ s : ColumnMask (h39366 0),
    potential39366 0 s ≤ maskCost s := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial39366
private theorem step39366_0 : ∀ s : ColumnMask (h39366 0),
    ∀ t : ColumnMask (h39366 1), ColumnLegal s t →
      potential39366 1 t ≤ potential39366 0 s + maskCost t := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step39366_0
private theorem step39366_1 : ∀ s : ColumnMask (h39366 1),
    ∀ t : ColumnMask (h39366 2), ColumnLegal s t →
      potential39366 2 t ≤ potential39366 1 s + maskCost t := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step39366_1
private theorem step39366_2 : ∀ s : ColumnMask (h39366 2),
    ∀ t : ColumnMask (h39366 3), ColumnLegal s t →
      potential39366 3 t ≤ potential39366 2 s + maskCost t := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step39366_2
private theorem step39366_3 : ∀ s : ColumnMask (h39366 3),
    ∀ t : ColumnMask (h39366 4), ColumnLegal s t →
      potential39366 4 t ≤ potential39366 3 s + maskCost t := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step39366_3
private theorem step39366_4 : ∀ s : ColumnMask (h39366 4),
    ∀ t : ColumnMask (h39366 5), ColumnLegal s t →
      potential39366 5 t ≤ potential39366 4 s + maskCost t := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step39366_4
private theorem step39366_5 : ∀ s : ColumnMask (h39366 5),
    ∀ t : ColumnMask (h39366 6), ColumnLegal s t →
      potential39366 6 t ≤ potential39366 5 s + maskCost t := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step39366_5
private theorem step39366_6 : ∀ s : ColumnMask (h39366 6),
    ∀ t : ColumnMask (h39366 7), ColumnLegal s t →
      potential39366 7 t ≤ potential39366 6 s + maskCost t := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step39366_6
private theorem step39366_7 : ∀ s : ColumnMask (h39366 7),
    ∀ t : ColumnMask (h39366 8), ColumnLegal s t →
      potential39366 8 t ≤ potential39366 7 s + maskCost t := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step39366_7
private theorem step39366_8 : ∀ s : ColumnMask (h39366 8),
    ∀ t : ColumnMask (h39366 9), ColumnLegal s t →
      potential39366 9 t ≤ potential39366 8 s + maskCost t := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step39366_8
private theorem step39366_9 : ∀ s : ColumnMask (h39366 9),
    ∀ t : ColumnMask (h39366 10), ColumnLegal s t →
      potential39366 10 t ≤ potential39366 9 s + maskCost t := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step39366_9
private theorem step39366_10 : ∀ s : ColumnMask (h39366 10),
    ∀ t : ColumnMask (h39366 11), ColumnLegal s t →
      potential39366 11 t ≤ potential39366 10 s + maskCost t := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step39366_10
private theorem step39366_11 : ∀ s : ColumnMask (h39366 11),
    ∀ t : ColumnMask (h39366 12), ColumnLegal s t →
      potential39366 12 t ≤ potential39366 11 s + maskCost t := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step39366_11
private theorem step39366_12 : ∀ s : ColumnMask (h39366 12),
    ∀ t : ColumnMask (h39366 13), ColumnLegal s t →
      potential39366 13 t ≤ potential39366 12 s + maskCost t := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step39366_12
private theorem step39366_13 : ∀ s : ColumnMask (h39366 13),
    ∀ t : ColumnMask (h39366 14), ColumnLegal s t →
      potential39366 14 t ≤ potential39366 13 s + maskCost t := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step39366_13
private theorem step39366_14 : ∀ s : ColumnMask (h39366 14),
    ∀ t : ColumnMask (h39366 15), ColumnLegal s t →
      potential39366 15 t ≤ potential39366 14 s + maskCost t := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step39366_14

private theorem steps39366 : ∀ a : Fin 15, ∀ s : ColumnMask (h39366 a.val),
    ∀ t : ColumnMask (h39366 (a.val+1)), ColumnLegal s t →
      potential39366 (a.val+1) t ≤ potential39366 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step39366_0
  · exact step39366_1
  · exact step39366_2
  · exact step39366_3
  · exact step39366_4
  · exact step39366_5
  · exact step39366_6
  · exact step39366_7
  · exact step39366_8
  · exact step39366_9
  · exact step39366_10
  · exact step39366_11
  · exact step39366_12
  · exact step39366_13
  · exact step39366_14

private theorem terminal39366 : ∀ s : ColumnMask (h39366 15),
    28 ≤ potential39366 15 s := by
  simp only [potential39366,numPotential39366,h39366,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_39366 : G1At 39366 := by
  have hh : ∀ a : Fin 16, h39366 a.val = colSize 39366 a.val := by decide
  have hg : g 39366 = 28 := by decide
  have cert : ColumnLowerCertificate 16 h39366 28 :=
    { potential := potential39366
      initial := initial39366
      step := by
        intro a ha s t hl
        exact steps39366 ⟨a,by omega⟩ s t hl
      terminal := terminal39366 }
  apply certificate_g1 (height := h39366) (w := 16) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_39366
end Erdos168G1.BaseCases
