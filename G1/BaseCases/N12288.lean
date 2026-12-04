import G1.BaseData.N12288
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial12288 : ∀ s : ColumnMask (h12288 0),
    potential12288 0 s ≤ maskCost s := by
  simp only [potential12288,numPotential12288,h12288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial12288
private theorem step12288_0 : ∀ s : ColumnMask (h12288 0),
    ∀ t : ColumnMask (h12288 1), ColumnLegal s t →
      potential12288 1 t ≤ potential12288 0 s + maskCost t := by
  simp only [potential12288,numPotential12288,h12288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step12288_0
private theorem step12288_1 : ∀ s : ColumnMask (h12288 1),
    ∀ t : ColumnMask (h12288 2), ColumnLegal s t →
      potential12288 2 t ≤ potential12288 1 s + maskCost t := by
  simp only [potential12288,numPotential12288,h12288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step12288_1
private theorem step12288_2 : ∀ s : ColumnMask (h12288 2),
    ∀ t : ColumnMask (h12288 3), ColumnLegal s t →
      potential12288 3 t ≤ potential12288 2 s + maskCost t := by
  simp only [potential12288,numPotential12288,h12288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step12288_2
private theorem step12288_3 : ∀ s : ColumnMask (h12288 3),
    ∀ t : ColumnMask (h12288 4), ColumnLegal s t →
      potential12288 4 t ≤ potential12288 3 s + maskCost t := by
  simp only [potential12288,numPotential12288,h12288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step12288_3
private theorem step12288_4 : ∀ s : ColumnMask (h12288 4),
    ∀ t : ColumnMask (h12288 5), ColumnLegal s t →
      potential12288 5 t ≤ potential12288 4 s + maskCost t := by
  simp only [potential12288,numPotential12288,h12288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step12288_4
private theorem step12288_5 : ∀ s : ColumnMask (h12288 5),
    ∀ t : ColumnMask (h12288 6), ColumnLegal s t →
      potential12288 6 t ≤ potential12288 5 s + maskCost t := by
  simp only [potential12288,numPotential12288,h12288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step12288_5
private theorem step12288_6 : ∀ s : ColumnMask (h12288 6),
    ∀ t : ColumnMask (h12288 7), ColumnLegal s t →
      potential12288 7 t ≤ potential12288 6 s + maskCost t := by
  simp only [potential12288,numPotential12288,h12288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step12288_6
private theorem step12288_7 : ∀ s : ColumnMask (h12288 7),
    ∀ t : ColumnMask (h12288 8), ColumnLegal s t →
      potential12288 8 t ≤ potential12288 7 s + maskCost t := by
  simp only [potential12288,numPotential12288,h12288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step12288_7
private theorem step12288_8 : ∀ s : ColumnMask (h12288 8),
    ∀ t : ColumnMask (h12288 9), ColumnLegal s t →
      potential12288 9 t ≤ potential12288 8 s + maskCost t := by
  simp only [potential12288,numPotential12288,h12288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step12288_8
private theorem step12288_9 : ∀ s : ColumnMask (h12288 9),
    ∀ t : ColumnMask (h12288 10), ColumnLegal s t →
      potential12288 10 t ≤ potential12288 9 s + maskCost t := by
  simp only [potential12288,numPotential12288,h12288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step12288_9
private theorem step12288_10 : ∀ s : ColumnMask (h12288 10),
    ∀ t : ColumnMask (h12288 11), ColumnLegal s t →
      potential12288 11 t ≤ potential12288 10 s + maskCost t := by
  simp only [potential12288,numPotential12288,h12288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step12288_10
private theorem step12288_11 : ∀ s : ColumnMask (h12288 11),
    ∀ t : ColumnMask (h12288 12), ColumnLegal s t →
      potential12288 12 t ≤ potential12288 11 s + maskCost t := by
  simp only [potential12288,numPotential12288,h12288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step12288_11
private theorem step12288_12 : ∀ s : ColumnMask (h12288 12),
    ∀ t : ColumnMask (h12288 13), ColumnLegal s t →
      potential12288 13 t ≤ potential12288 12 s + maskCost t := by
  simp only [potential12288,numPotential12288,h12288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step12288_12

private theorem steps12288 : ∀ a : Fin 13, ∀ s : ColumnMask (h12288 a.val),
    ∀ t : ColumnMask (h12288 (a.val+1)), ColumnLegal s t →
      potential12288 (a.val+1) t ≤ potential12288 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step12288_0
  · exact step12288_1
  · exact step12288_2
  · exact step12288_3
  · exact step12288_4
  · exact step12288_5
  · exact step12288_6
  · exact step12288_7
  · exact step12288_8
  · exact step12288_9
  · exact step12288_10
  · exact step12288_11
  · exact step12288_12

private theorem terminal12288 : ∀ s : ColumnMask (h12288 13),
    22 ≤ potential12288 13 s := by
  simp only [potential12288,numPotential12288,h12288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_12288 : G1At 12288 := by
  have hh : ∀ a : Fin 14, h12288 a.val = colSize 12288 a.val := by decide
  have hg : g 12288 = 22 := by decide
  have cert : ColumnLowerCertificate 14 h12288 22 :=
    { potential := potential12288
      initial := initial12288
      step := by
        intro a ha s t hl
        exact steps12288 ⟨a,by omega⟩ s t hl
      terminal := terminal12288 }
  apply certificate_g1 (height := h12288) (w := 14) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_12288
end Erdos168G1.BaseCases
