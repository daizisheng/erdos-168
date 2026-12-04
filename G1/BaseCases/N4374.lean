import G1.BaseData.N4374
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial4374 : ∀ s : ColumnMask (h4374 0),
    potential4374 0 s ≤ maskCost s := by
  simp only [potential4374,numPotential4374,h4374,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial4374
private theorem step4374_0 : ∀ s : ColumnMask (h4374 0),
    ∀ t : ColumnMask (h4374 1), ColumnLegal s t →
      potential4374 1 t ≤ potential4374 0 s + maskCost t := by
  simp only [potential4374,numPotential4374,h4374,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4374_0
private theorem step4374_1 : ∀ s : ColumnMask (h4374 1),
    ∀ t : ColumnMask (h4374 2), ColumnLegal s t →
      potential4374 2 t ≤ potential4374 1 s + maskCost t := by
  simp only [potential4374,numPotential4374,h4374,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4374_1
private theorem step4374_2 : ∀ s : ColumnMask (h4374 2),
    ∀ t : ColumnMask (h4374 3), ColumnLegal s t →
      potential4374 3 t ≤ potential4374 2 s + maskCost t := by
  simp only [potential4374,numPotential4374,h4374,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4374_2
private theorem step4374_3 : ∀ s : ColumnMask (h4374 3),
    ∀ t : ColumnMask (h4374 4), ColumnLegal s t →
      potential4374 4 t ≤ potential4374 3 s + maskCost t := by
  simp only [potential4374,numPotential4374,h4374,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4374_3
private theorem step4374_4 : ∀ s : ColumnMask (h4374 4),
    ∀ t : ColumnMask (h4374 5), ColumnLegal s t →
      potential4374 5 t ≤ potential4374 4 s + maskCost t := by
  simp only [potential4374,numPotential4374,h4374,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4374_4
private theorem step4374_5 : ∀ s : ColumnMask (h4374 5),
    ∀ t : ColumnMask (h4374 6), ColumnLegal s t →
      potential4374 6 t ≤ potential4374 5 s + maskCost t := by
  simp only [potential4374,numPotential4374,h4374,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4374_5
private theorem step4374_6 : ∀ s : ColumnMask (h4374 6),
    ∀ t : ColumnMask (h4374 7), ColumnLegal s t →
      potential4374 7 t ≤ potential4374 6 s + maskCost t := by
  simp only [potential4374,numPotential4374,h4374,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4374_6
private theorem step4374_7 : ∀ s : ColumnMask (h4374 7),
    ∀ t : ColumnMask (h4374 8), ColumnLegal s t →
      potential4374 8 t ≤ potential4374 7 s + maskCost t := by
  simp only [potential4374,numPotential4374,h4374,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4374_7
private theorem step4374_8 : ∀ s : ColumnMask (h4374 8),
    ∀ t : ColumnMask (h4374 9), ColumnLegal s t →
      potential4374 9 t ≤ potential4374 8 s + maskCost t := by
  simp only [potential4374,numPotential4374,h4374,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4374_8
private theorem step4374_9 : ∀ s : ColumnMask (h4374 9),
    ∀ t : ColumnMask (h4374 10), ColumnLegal s t →
      potential4374 10 t ≤ potential4374 9 s + maskCost t := by
  simp only [potential4374,numPotential4374,h4374,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4374_9
private theorem step4374_10 : ∀ s : ColumnMask (h4374 10),
    ∀ t : ColumnMask (h4374 11), ColumnLegal s t →
      potential4374 11 t ≤ potential4374 10 s + maskCost t := by
  simp only [potential4374,numPotential4374,h4374,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4374_10
private theorem step4374_11 : ∀ s : ColumnMask (h4374 11),
    ∀ t : ColumnMask (h4374 12), ColumnLegal s t →
      potential4374 12 t ≤ potential4374 11 s + maskCost t := by
  simp only [potential4374,numPotential4374,h4374,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step4374_11

private theorem steps4374 : ∀ a : Fin 12, ∀ s : ColumnMask (h4374 a.val),
    ∀ t : ColumnMask (h4374 (a.val+1)), ColumnLegal s t →
      potential4374 (a.val+1) t ≤ potential4374 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step4374_0
  · exact step4374_1
  · exact step4374_2
  · exact step4374_3
  · exact step4374_4
  · exact step4374_5
  · exact step4374_6
  · exact step4374_7
  · exact step4374_8
  · exact step4374_9
  · exact step4374_10
  · exact step4374_11

private theorem terminal4374 : ∀ s : ColumnMask (h4374 12),
    18 ≤ potential4374 12 s := by
  simp only [potential4374,numPotential4374,h4374,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_4374 : G1At 4374 := by
  have hh : ∀ a : Fin 13, h4374 a.val = colSize 4374 a.val := by decide
  have hg : g 4374 = 18 := by decide
  have cert : ColumnLowerCertificate 13 h4374 18 :=
    { potential := potential4374
      initial := initial4374
      step := by
        intro a ha s t hl
        exact steps4374 ⟨a,by omega⟩ s t hl
      terminal := terminal4374 }
  apply certificate_g1 (height := h4374) (w := 13) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_4374
end Erdos168G1.BaseCases
