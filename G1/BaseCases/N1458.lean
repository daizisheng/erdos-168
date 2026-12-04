import G1.BaseData.N1458
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial1458 : ∀ s : ColumnMask (h1458 0),
    potential1458 0 s ≤ maskCost s := by
  simp only [potential1458,numPotential1458,h1458,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial1458
private theorem step1458_0 : ∀ s : ColumnMask (h1458 0),
    ∀ t : ColumnMask (h1458 1), ColumnLegal s t →
      potential1458 1 t ≤ potential1458 0 s + maskCost t := by
  simp only [potential1458,numPotential1458,h1458,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1458_0
private theorem step1458_1 : ∀ s : ColumnMask (h1458 1),
    ∀ t : ColumnMask (h1458 2), ColumnLegal s t →
      potential1458 2 t ≤ potential1458 1 s + maskCost t := by
  simp only [potential1458,numPotential1458,h1458,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1458_1
private theorem step1458_2 : ∀ s : ColumnMask (h1458 2),
    ∀ t : ColumnMask (h1458 3), ColumnLegal s t →
      potential1458 3 t ≤ potential1458 2 s + maskCost t := by
  simp only [potential1458,numPotential1458,h1458,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1458_2
private theorem step1458_3 : ∀ s : ColumnMask (h1458 3),
    ∀ t : ColumnMask (h1458 4), ColumnLegal s t →
      potential1458 4 t ≤ potential1458 3 s + maskCost t := by
  simp only [potential1458,numPotential1458,h1458,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1458_3
private theorem step1458_4 : ∀ s : ColumnMask (h1458 4),
    ∀ t : ColumnMask (h1458 5), ColumnLegal s t →
      potential1458 5 t ≤ potential1458 4 s + maskCost t := by
  simp only [potential1458,numPotential1458,h1458,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1458_4
private theorem step1458_5 : ∀ s : ColumnMask (h1458 5),
    ∀ t : ColumnMask (h1458 6), ColumnLegal s t →
      potential1458 6 t ≤ potential1458 5 s + maskCost t := by
  simp only [potential1458,numPotential1458,h1458,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1458_5
private theorem step1458_6 : ∀ s : ColumnMask (h1458 6),
    ∀ t : ColumnMask (h1458 7), ColumnLegal s t →
      potential1458 7 t ≤ potential1458 6 s + maskCost t := by
  simp only [potential1458,numPotential1458,h1458,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1458_6
private theorem step1458_7 : ∀ s : ColumnMask (h1458 7),
    ∀ t : ColumnMask (h1458 8), ColumnLegal s t →
      potential1458 8 t ≤ potential1458 7 s + maskCost t := by
  simp only [potential1458,numPotential1458,h1458,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1458_7
private theorem step1458_8 : ∀ s : ColumnMask (h1458 8),
    ∀ t : ColumnMask (h1458 9), ColumnLegal s t →
      potential1458 9 t ≤ potential1458 8 s + maskCost t := by
  simp only [potential1458,numPotential1458,h1458,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1458_8
private theorem step1458_9 : ∀ s : ColumnMask (h1458 9),
    ∀ t : ColumnMask (h1458 10), ColumnLegal s t →
      potential1458 10 t ≤ potential1458 9 s + maskCost t := by
  simp only [potential1458,numPotential1458,h1458,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1458_9

private theorem steps1458 : ∀ a : Fin 10, ∀ s : ColumnMask (h1458 a.val),
    ∀ t : ColumnMask (h1458 (a.val+1)), ColumnLegal s t →
      potential1458 (a.val+1) t ≤ potential1458 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step1458_0
  · exact step1458_1
  · exact step1458_2
  · exact step1458_3
  · exact step1458_4
  · exact step1458_5
  · exact step1458_6
  · exact step1458_7
  · exact step1458_8
  · exact step1458_9

private theorem terminal1458 : ∀ s : ColumnMask (h1458 10),
    14 ≤ potential1458 10 s := by
  simp only [potential1458,numPotential1458,h1458,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_1458 : G1At 1458 := by
  have hh : ∀ a : Fin 11, h1458 a.val = colSize 1458 a.val := by decide
  have hg : g 1458 = 14 := by decide
  have cert : ColumnLowerCertificate 11 h1458 14 :=
    { potential := potential1458
      initial := initial1458
      step := by
        intro a ha s t hl
        exact steps1458 ⟨a,by omega⟩ s t hl
      terminal := terminal1458 }
  apply certificate_g1 (height := h1458) (w := 11) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_1458
end Erdos168G1.BaseCases
