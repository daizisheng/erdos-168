import G1.BaseData.N1024
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial1024 : ∀ s : ColumnMask (h1024 0),
    potential1024 0 s ≤ maskCost s := by
  simp only [potential1024,numPotential1024,h1024,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial1024
private theorem step1024_0 : ∀ s : ColumnMask (h1024 0),
    ∀ t : ColumnMask (h1024 1), ColumnLegal s t →
      potential1024 1 t ≤ potential1024 0 s + maskCost t := by
  simp only [potential1024,numPotential1024,h1024,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1024_0
private theorem step1024_1 : ∀ s : ColumnMask (h1024 1),
    ∀ t : ColumnMask (h1024 2), ColumnLegal s t →
      potential1024 2 t ≤ potential1024 1 s + maskCost t := by
  simp only [potential1024,numPotential1024,h1024,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1024_1
private theorem step1024_2 : ∀ s : ColumnMask (h1024 2),
    ∀ t : ColumnMask (h1024 3), ColumnLegal s t →
      potential1024 3 t ≤ potential1024 2 s + maskCost t := by
  simp only [potential1024,numPotential1024,h1024,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1024_2
private theorem step1024_3 : ∀ s : ColumnMask (h1024 3),
    ∀ t : ColumnMask (h1024 4), ColumnLegal s t →
      potential1024 4 t ≤ potential1024 3 s + maskCost t := by
  simp only [potential1024,numPotential1024,h1024,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1024_3
private theorem step1024_4 : ∀ s : ColumnMask (h1024 4),
    ∀ t : ColumnMask (h1024 5), ColumnLegal s t →
      potential1024 5 t ≤ potential1024 4 s + maskCost t := by
  simp only [potential1024,numPotential1024,h1024,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1024_4
private theorem step1024_5 : ∀ s : ColumnMask (h1024 5),
    ∀ t : ColumnMask (h1024 6), ColumnLegal s t →
      potential1024 6 t ≤ potential1024 5 s + maskCost t := by
  simp only [potential1024,numPotential1024,h1024,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1024_5
private theorem step1024_6 : ∀ s : ColumnMask (h1024 6),
    ∀ t : ColumnMask (h1024 7), ColumnLegal s t →
      potential1024 7 t ≤ potential1024 6 s + maskCost t := by
  simp only [potential1024,numPotential1024,h1024,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1024_6
private theorem step1024_7 : ∀ s : ColumnMask (h1024 7),
    ∀ t : ColumnMask (h1024 8), ColumnLegal s t →
      potential1024 8 t ≤ potential1024 7 s + maskCost t := by
  simp only [potential1024,numPotential1024,h1024,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1024_7
private theorem step1024_8 : ∀ s : ColumnMask (h1024 8),
    ∀ t : ColumnMask (h1024 9), ColumnLegal s t →
      potential1024 9 t ≤ potential1024 8 s + maskCost t := by
  simp only [potential1024,numPotential1024,h1024,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1024_8
private theorem step1024_9 : ∀ s : ColumnMask (h1024 9),
    ∀ t : ColumnMask (h1024 10), ColumnLegal s t →
      potential1024 10 t ≤ potential1024 9 s + maskCost t := by
  simp only [potential1024,numPotential1024,h1024,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1024_9

private theorem steps1024 : ∀ a : Fin 10, ∀ s : ColumnMask (h1024 a.val),
    ∀ t : ColumnMask (h1024 (a.val+1)), ColumnLegal s t →
      potential1024 (a.val+1) t ≤ potential1024 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step1024_0
  · exact step1024_1
  · exact step1024_2
  · exact step1024_3
  · exact step1024_4
  · exact step1024_5
  · exact step1024_6
  · exact step1024_7
  · exact step1024_8
  · exact step1024_9

private theorem terminal1024 : ∀ s : ColumnMask (h1024 10),
    13 ≤ potential1024 10 s := by
  simp only [potential1024,numPotential1024,h1024,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_1024 : G1At 1024 := by
  have hh : ∀ a : Fin 11, h1024 a.val = colSize 1024 a.val := by decide
  have hg : g 1024 = 13 := by decide
  have cert : ColumnLowerCertificate 11 h1024 13 :=
    { potential := potential1024
      initial := initial1024
      step := by
        intro a ha s t hl
        exact steps1024 ⟨a,by omega⟩ s t hl
      terminal := terminal1024 }
  apply certificate_g1 (height := h1024) (w := 11) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_1024
end Erdos168G1.BaseCases
