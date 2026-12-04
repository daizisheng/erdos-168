import G1.BaseData.N1728
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial1728 : ∀ s : ColumnMask (h1728 0),
    potential1728 0 s ≤ maskCost s := by
  simp only [potential1728,numPotential1728,h1728,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial1728
private theorem step1728_0 : ∀ s : ColumnMask (h1728 0),
    ∀ t : ColumnMask (h1728 1), ColumnLegal s t →
      potential1728 1 t ≤ potential1728 0 s + maskCost t := by
  simp only [potential1728,numPotential1728,h1728,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1728_0
private theorem step1728_1 : ∀ s : ColumnMask (h1728 1),
    ∀ t : ColumnMask (h1728 2), ColumnLegal s t →
      potential1728 2 t ≤ potential1728 1 s + maskCost t := by
  simp only [potential1728,numPotential1728,h1728,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1728_1
private theorem step1728_2 : ∀ s : ColumnMask (h1728 2),
    ∀ t : ColumnMask (h1728 3), ColumnLegal s t →
      potential1728 3 t ≤ potential1728 2 s + maskCost t := by
  simp only [potential1728,numPotential1728,h1728,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1728_2
private theorem step1728_3 : ∀ s : ColumnMask (h1728 3),
    ∀ t : ColumnMask (h1728 4), ColumnLegal s t →
      potential1728 4 t ≤ potential1728 3 s + maskCost t := by
  simp only [potential1728,numPotential1728,h1728,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1728_3
private theorem step1728_4 : ∀ s : ColumnMask (h1728 4),
    ∀ t : ColumnMask (h1728 5), ColumnLegal s t →
      potential1728 5 t ≤ potential1728 4 s + maskCost t := by
  simp only [potential1728,numPotential1728,h1728,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1728_4
private theorem step1728_5 : ∀ s : ColumnMask (h1728 5),
    ∀ t : ColumnMask (h1728 6), ColumnLegal s t →
      potential1728 6 t ≤ potential1728 5 s + maskCost t := by
  simp only [potential1728,numPotential1728,h1728,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1728_5
private theorem step1728_6 : ∀ s : ColumnMask (h1728 6),
    ∀ t : ColumnMask (h1728 7), ColumnLegal s t →
      potential1728 7 t ≤ potential1728 6 s + maskCost t := by
  simp only [potential1728,numPotential1728,h1728,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1728_6
private theorem step1728_7 : ∀ s : ColumnMask (h1728 7),
    ∀ t : ColumnMask (h1728 8), ColumnLegal s t →
      potential1728 8 t ≤ potential1728 7 s + maskCost t := by
  simp only [potential1728,numPotential1728,h1728,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1728_7
private theorem step1728_8 : ∀ s : ColumnMask (h1728 8),
    ∀ t : ColumnMask (h1728 9), ColumnLegal s t →
      potential1728 9 t ≤ potential1728 8 s + maskCost t := by
  simp only [potential1728,numPotential1728,h1728,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1728_8
private theorem step1728_9 : ∀ s : ColumnMask (h1728 9),
    ∀ t : ColumnMask (h1728 10), ColumnLegal s t →
      potential1728 10 t ≤ potential1728 9 s + maskCost t := by
  simp only [potential1728,numPotential1728,h1728,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1728_9

private theorem steps1728 : ∀ a : Fin 10, ∀ s : ColumnMask (h1728 a.val),
    ∀ t : ColumnMask (h1728 (a.val+1)), ColumnLegal s t →
      potential1728 (a.val+1) t ≤ potential1728 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step1728_0
  · exact step1728_1
  · exact step1728_2
  · exact step1728_3
  · exact step1728_4
  · exact step1728_5
  · exact step1728_6
  · exact step1728_7
  · exact step1728_8
  · exact step1728_9

private theorem terminal1728 : ∀ s : ColumnMask (h1728 10),
    15 ≤ potential1728 10 s := by
  simp only [potential1728,numPotential1728,h1728,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_1728 : G1At 1728 := by
  have hh : ∀ a : Fin 11, h1728 a.val = colSize 1728 a.val := by decide
  have hg : g 1728 = 15 := by decide
  have cert : ColumnLowerCertificate 11 h1728 15 :=
    { potential := potential1728
      initial := initial1728
      step := by
        intro a ha s t hl
        exact steps1728 ⟨a,by omega⟩ s t hl
      terminal := terminal1728 }
  apply certificate_g1 (height := h1728) (w := 11) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_1728
end Erdos168G1.BaseCases
