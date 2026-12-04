import G1.BaseData.N20736
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial20736 : ∀ s : ColumnMask (h20736 0),
    potential20736 0 s ≤ maskCost s := by
  simp only [potential20736,numPotential20736,h20736,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial20736
private theorem step20736_0 : ∀ s : ColumnMask (h20736 0),
    ∀ t : ColumnMask (h20736 1), ColumnLegal s t →
      potential20736 1 t ≤ potential20736 0 s + maskCost t := by
  simp only [potential20736,numPotential20736,h20736,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step20736_0
private theorem step20736_1 : ∀ s : ColumnMask (h20736 1),
    ∀ t : ColumnMask (h20736 2), ColumnLegal s t →
      potential20736 2 t ≤ potential20736 1 s + maskCost t := by
  simp only [potential20736,numPotential20736,h20736,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step20736_1
private theorem step20736_2 : ∀ s : ColumnMask (h20736 2),
    ∀ t : ColumnMask (h20736 3), ColumnLegal s t →
      potential20736 3 t ≤ potential20736 2 s + maskCost t := by
  simp only [potential20736,numPotential20736,h20736,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step20736_2
private theorem step20736_3 : ∀ s : ColumnMask (h20736 3),
    ∀ t : ColumnMask (h20736 4), ColumnLegal s t →
      potential20736 4 t ≤ potential20736 3 s + maskCost t := by
  simp only [potential20736,numPotential20736,h20736,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step20736_3
private theorem step20736_4 : ∀ s : ColumnMask (h20736 4),
    ∀ t : ColumnMask (h20736 5), ColumnLegal s t →
      potential20736 5 t ≤ potential20736 4 s + maskCost t := by
  simp only [potential20736,numPotential20736,h20736,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step20736_4
private theorem step20736_5 : ∀ s : ColumnMask (h20736 5),
    ∀ t : ColumnMask (h20736 6), ColumnLegal s t →
      potential20736 6 t ≤ potential20736 5 s + maskCost t := by
  simp only [potential20736,numPotential20736,h20736,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step20736_5
private theorem step20736_6 : ∀ s : ColumnMask (h20736 6),
    ∀ t : ColumnMask (h20736 7), ColumnLegal s t →
      potential20736 7 t ≤ potential20736 6 s + maskCost t := by
  simp only [potential20736,numPotential20736,h20736,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step20736_6
private theorem step20736_7 : ∀ s : ColumnMask (h20736 7),
    ∀ t : ColumnMask (h20736 8), ColumnLegal s t →
      potential20736 8 t ≤ potential20736 7 s + maskCost t := by
  simp only [potential20736,numPotential20736,h20736,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step20736_7
private theorem step20736_8 : ∀ s : ColumnMask (h20736 8),
    ∀ t : ColumnMask (h20736 9), ColumnLegal s t →
      potential20736 9 t ≤ potential20736 8 s + maskCost t := by
  simp only [potential20736,numPotential20736,h20736,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step20736_8
private theorem step20736_9 : ∀ s : ColumnMask (h20736 9),
    ∀ t : ColumnMask (h20736 10), ColumnLegal s t →
      potential20736 10 t ≤ potential20736 9 s + maskCost t := by
  simp only [potential20736,numPotential20736,h20736,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step20736_9
private theorem step20736_10 : ∀ s : ColumnMask (h20736 10),
    ∀ t : ColumnMask (h20736 11), ColumnLegal s t →
      potential20736 11 t ≤ potential20736 10 s + maskCost t := by
  simp only [potential20736,numPotential20736,h20736,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step20736_10
private theorem step20736_11 : ∀ s : ColumnMask (h20736 11),
    ∀ t : ColumnMask (h20736 12), ColumnLegal s t →
      potential20736 12 t ≤ potential20736 11 s + maskCost t := by
  simp only [potential20736,numPotential20736,h20736,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step20736_11
private theorem step20736_12 : ∀ s : ColumnMask (h20736 12),
    ∀ t : ColumnMask (h20736 13), ColumnLegal s t →
      potential20736 13 t ≤ potential20736 12 s + maskCost t := by
  simp only [potential20736,numPotential20736,h20736,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step20736_12
private theorem step20736_13 : ∀ s : ColumnMask (h20736 13),
    ∀ t : ColumnMask (h20736 14), ColumnLegal s t →
      potential20736 14 t ≤ potential20736 13 s + maskCost t := by
  simp only [potential20736,numPotential20736,h20736,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step20736_13

private theorem steps20736 : ∀ a : Fin 14, ∀ s : ColumnMask (h20736 a.val),
    ∀ t : ColumnMask (h20736 (a.val+1)), ColumnLegal s t →
      potential20736 (a.val+1) t ≤ potential20736 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step20736_0
  · exact step20736_1
  · exact step20736_2
  · exact step20736_3
  · exact step20736_4
  · exact step20736_5
  · exact step20736_6
  · exact step20736_7
  · exact step20736_8
  · exact step20736_9
  · exact step20736_10
  · exact step20736_11
  · exact step20736_12
  · exact step20736_13

private theorem terminal20736 : ∀ s : ColumnMask (h20736 14),
    25 ≤ potential20736 14 s := by
  simp only [potential20736,numPotential20736,h20736,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_20736 : G1At 20736 := by
  have hh : ∀ a : Fin 15, h20736 a.val = colSize 20736 a.val := by decide
  have hg : g 20736 = 25 := by decide
  have cert : ColumnLowerCertificate 15 h20736 25 :=
    { potential := potential20736
      initial := initial20736
      step := by
        intro a ha s t hl
        exact steps20736 ⟨a,by omega⟩ s t hl
      terminal := terminal20736 }
  apply certificate_g1 (height := h20736) (w := 15) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_20736
end Erdos168G1.BaseCases
