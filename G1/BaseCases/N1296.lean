import G1.BaseData.N1296
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial1296 : ∀ s : ColumnMask (h1296 0),
    potential1296 0 s ≤ maskCost s := by
  simp only [potential1296,numPotential1296,h1296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial1296
private theorem step1296_0 : ∀ s : ColumnMask (h1296 0),
    ∀ t : ColumnMask (h1296 1), ColumnLegal s t →
      potential1296 1 t ≤ potential1296 0 s + maskCost t := by
  simp only [potential1296,numPotential1296,h1296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1296_0
private theorem step1296_1 : ∀ s : ColumnMask (h1296 1),
    ∀ t : ColumnMask (h1296 2), ColumnLegal s t →
      potential1296 2 t ≤ potential1296 1 s + maskCost t := by
  simp only [potential1296,numPotential1296,h1296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1296_1
private theorem step1296_2 : ∀ s : ColumnMask (h1296 2),
    ∀ t : ColumnMask (h1296 3), ColumnLegal s t →
      potential1296 3 t ≤ potential1296 2 s + maskCost t := by
  simp only [potential1296,numPotential1296,h1296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1296_2
private theorem step1296_3 : ∀ s : ColumnMask (h1296 3),
    ∀ t : ColumnMask (h1296 4), ColumnLegal s t →
      potential1296 4 t ≤ potential1296 3 s + maskCost t := by
  simp only [potential1296,numPotential1296,h1296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1296_3
private theorem step1296_4 : ∀ s : ColumnMask (h1296 4),
    ∀ t : ColumnMask (h1296 5), ColumnLegal s t →
      potential1296 5 t ≤ potential1296 4 s + maskCost t := by
  simp only [potential1296,numPotential1296,h1296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1296_4
private theorem step1296_5 : ∀ s : ColumnMask (h1296 5),
    ∀ t : ColumnMask (h1296 6), ColumnLegal s t →
      potential1296 6 t ≤ potential1296 5 s + maskCost t := by
  simp only [potential1296,numPotential1296,h1296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1296_5
private theorem step1296_6 : ∀ s : ColumnMask (h1296 6),
    ∀ t : ColumnMask (h1296 7), ColumnLegal s t →
      potential1296 7 t ≤ potential1296 6 s + maskCost t := by
  simp only [potential1296,numPotential1296,h1296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1296_6
private theorem step1296_7 : ∀ s : ColumnMask (h1296 7),
    ∀ t : ColumnMask (h1296 8), ColumnLegal s t →
      potential1296 8 t ≤ potential1296 7 s + maskCost t := by
  simp only [potential1296,numPotential1296,h1296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1296_7
private theorem step1296_8 : ∀ s : ColumnMask (h1296 8),
    ∀ t : ColumnMask (h1296 9), ColumnLegal s t →
      potential1296 9 t ≤ potential1296 8 s + maskCost t := by
  simp only [potential1296,numPotential1296,h1296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1296_8
private theorem step1296_9 : ∀ s : ColumnMask (h1296 9),
    ∀ t : ColumnMask (h1296 10), ColumnLegal s t →
      potential1296 10 t ≤ potential1296 9 s + maskCost t := by
  simp only [potential1296,numPotential1296,h1296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1296_9

private theorem steps1296 : ∀ a : Fin 10, ∀ s : ColumnMask (h1296 a.val),
    ∀ t : ColumnMask (h1296 (a.val+1)), ColumnLegal s t →
      potential1296 (a.val+1) t ≤ potential1296 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step1296_0
  · exact step1296_1
  · exact step1296_2
  · exact step1296_3
  · exact step1296_4
  · exact step1296_5
  · exact step1296_6
  · exact step1296_7
  · exact step1296_8
  · exact step1296_9

private theorem terminal1296 : ∀ s : ColumnMask (h1296 10),
    13 ≤ potential1296 10 s := by
  simp only [potential1296,numPotential1296,h1296,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_1296 : G1At 1296 := by
  have hh : ∀ a : Fin 11, h1296 a.val = colSize 1296 a.val := by decide
  have hg : g 1296 = 13 := by decide
  have cert : ColumnLowerCertificate 11 h1296 13 :=
    { potential := potential1296
      initial := initial1296
      step := by
        intro a ha s t hl
        exact steps1296 ⟨a,by omega⟩ s t hl
      terminal := terminal1296 }
  apply certificate_g1 (height := h1296) (w := 11) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_1296
end Erdos168G1.BaseCases
