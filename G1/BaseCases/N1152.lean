import G1.BaseData.N1152
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial1152 : ∀ s : ColumnMask (h1152 0),
    potential1152 0 s ≤ maskCost s := by
  simp only [potential1152,numPotential1152,h1152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial1152
private theorem step1152_0 : ∀ s : ColumnMask (h1152 0),
    ∀ t : ColumnMask (h1152 1), ColumnLegal s t →
      potential1152 1 t ≤ potential1152 0 s + maskCost t := by
  simp only [potential1152,numPotential1152,h1152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1152_0
private theorem step1152_1 : ∀ s : ColumnMask (h1152 1),
    ∀ t : ColumnMask (h1152 2), ColumnLegal s t →
      potential1152 2 t ≤ potential1152 1 s + maskCost t := by
  simp only [potential1152,numPotential1152,h1152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1152_1
private theorem step1152_2 : ∀ s : ColumnMask (h1152 2),
    ∀ t : ColumnMask (h1152 3), ColumnLegal s t →
      potential1152 3 t ≤ potential1152 2 s + maskCost t := by
  simp only [potential1152,numPotential1152,h1152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1152_2
private theorem step1152_3 : ∀ s : ColumnMask (h1152 3),
    ∀ t : ColumnMask (h1152 4), ColumnLegal s t →
      potential1152 4 t ≤ potential1152 3 s + maskCost t := by
  simp only [potential1152,numPotential1152,h1152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1152_3
private theorem step1152_4 : ∀ s : ColumnMask (h1152 4),
    ∀ t : ColumnMask (h1152 5), ColumnLegal s t →
      potential1152 5 t ≤ potential1152 4 s + maskCost t := by
  simp only [potential1152,numPotential1152,h1152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1152_4
private theorem step1152_5 : ∀ s : ColumnMask (h1152 5),
    ∀ t : ColumnMask (h1152 6), ColumnLegal s t →
      potential1152 6 t ≤ potential1152 5 s + maskCost t := by
  simp only [potential1152,numPotential1152,h1152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1152_5
private theorem step1152_6 : ∀ s : ColumnMask (h1152 6),
    ∀ t : ColumnMask (h1152 7), ColumnLegal s t →
      potential1152 7 t ≤ potential1152 6 s + maskCost t := by
  simp only [potential1152,numPotential1152,h1152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1152_6
private theorem step1152_7 : ∀ s : ColumnMask (h1152 7),
    ∀ t : ColumnMask (h1152 8), ColumnLegal s t →
      potential1152 8 t ≤ potential1152 7 s + maskCost t := by
  simp only [potential1152,numPotential1152,h1152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1152_7
private theorem step1152_8 : ∀ s : ColumnMask (h1152 8),
    ∀ t : ColumnMask (h1152 9), ColumnLegal s t →
      potential1152 9 t ≤ potential1152 8 s + maskCost t := by
  simp only [potential1152,numPotential1152,h1152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1152_8
private theorem step1152_9 : ∀ s : ColumnMask (h1152 9),
    ∀ t : ColumnMask (h1152 10), ColumnLegal s t →
      potential1152 10 t ≤ potential1152 9 s + maskCost t := by
  simp only [potential1152,numPotential1152,h1152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1152_9

private theorem steps1152 : ∀ a : Fin 10, ∀ s : ColumnMask (h1152 a.val),
    ∀ t : ColumnMask (h1152 (a.val+1)), ColumnLegal s t →
      potential1152 (a.val+1) t ≤ potential1152 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step1152_0
  · exact step1152_1
  · exact step1152_2
  · exact step1152_3
  · exact step1152_4
  · exact step1152_5
  · exact step1152_6
  · exact step1152_7
  · exact step1152_8
  · exact step1152_9

private theorem terminal1152 : ∀ s : ColumnMask (h1152 10),
    13 ≤ potential1152 10 s := by
  simp only [potential1152,numPotential1152,h1152,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_1152 : G1At 1152 := by
  have hh : ∀ a : Fin 11, h1152 a.val = colSize 1152 a.val := by decide
  have hg : g 1152 = 13 := by decide
  have cert : ColumnLowerCertificate 11 h1152 13 :=
    { potential := potential1152
      initial := initial1152
      step := by
        intro a ha s t hl
        exact steps1152 ⟨a,by omega⟩ s t hl
      terminal := terminal1152 }
  apply certificate_g1 (height := h1152) (w := 11) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_1152
end Erdos168G1.BaseCases
