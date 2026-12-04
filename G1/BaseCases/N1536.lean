import G1.BaseData.N1536
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial1536 : ∀ s : ColumnMask (h1536 0),
    potential1536 0 s ≤ maskCost s := by
  simp only [potential1536,numPotential1536,h1536,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial1536
private theorem step1536_0 : ∀ s : ColumnMask (h1536 0),
    ∀ t : ColumnMask (h1536 1), ColumnLegal s t →
      potential1536 1 t ≤ potential1536 0 s + maskCost t := by
  simp only [potential1536,numPotential1536,h1536,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1536_0
private theorem step1536_1 : ∀ s : ColumnMask (h1536 1),
    ∀ t : ColumnMask (h1536 2), ColumnLegal s t →
      potential1536 2 t ≤ potential1536 1 s + maskCost t := by
  simp only [potential1536,numPotential1536,h1536,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1536_1
private theorem step1536_2 : ∀ s : ColumnMask (h1536 2),
    ∀ t : ColumnMask (h1536 3), ColumnLegal s t →
      potential1536 3 t ≤ potential1536 2 s + maskCost t := by
  simp only [potential1536,numPotential1536,h1536,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1536_2
private theorem step1536_3 : ∀ s : ColumnMask (h1536 3),
    ∀ t : ColumnMask (h1536 4), ColumnLegal s t →
      potential1536 4 t ≤ potential1536 3 s + maskCost t := by
  simp only [potential1536,numPotential1536,h1536,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1536_3
private theorem step1536_4 : ∀ s : ColumnMask (h1536 4),
    ∀ t : ColumnMask (h1536 5), ColumnLegal s t →
      potential1536 5 t ≤ potential1536 4 s + maskCost t := by
  simp only [potential1536,numPotential1536,h1536,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1536_4
private theorem step1536_5 : ∀ s : ColumnMask (h1536 5),
    ∀ t : ColumnMask (h1536 6), ColumnLegal s t →
      potential1536 6 t ≤ potential1536 5 s + maskCost t := by
  simp only [potential1536,numPotential1536,h1536,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1536_5
private theorem step1536_6 : ∀ s : ColumnMask (h1536 6),
    ∀ t : ColumnMask (h1536 7), ColumnLegal s t →
      potential1536 7 t ≤ potential1536 6 s + maskCost t := by
  simp only [potential1536,numPotential1536,h1536,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1536_6
private theorem step1536_7 : ∀ s : ColumnMask (h1536 7),
    ∀ t : ColumnMask (h1536 8), ColumnLegal s t →
      potential1536 8 t ≤ potential1536 7 s + maskCost t := by
  simp only [potential1536,numPotential1536,h1536,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1536_7
private theorem step1536_8 : ∀ s : ColumnMask (h1536 8),
    ∀ t : ColumnMask (h1536 9), ColumnLegal s t →
      potential1536 9 t ≤ potential1536 8 s + maskCost t := by
  simp only [potential1536,numPotential1536,h1536,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1536_8
private theorem step1536_9 : ∀ s : ColumnMask (h1536 9),
    ∀ t : ColumnMask (h1536 10), ColumnLegal s t →
      potential1536 10 t ≤ potential1536 9 s + maskCost t := by
  simp only [potential1536,numPotential1536,h1536,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1536_9

private theorem steps1536 : ∀ a : Fin 10, ∀ s : ColumnMask (h1536 a.val),
    ∀ t : ColumnMask (h1536 (a.val+1)), ColumnLegal s t →
      potential1536 (a.val+1) t ≤ potential1536 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step1536_0
  · exact step1536_1
  · exact step1536_2
  · exact step1536_3
  · exact step1536_4
  · exact step1536_5
  · exact step1536_6
  · exact step1536_7
  · exact step1536_8
  · exact step1536_9

private theorem terminal1536 : ∀ s : ColumnMask (h1536 10),
    14 ≤ potential1536 10 s := by
  simp only [potential1536,numPotential1536,h1536,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_1536 : G1At 1536 := by
  have hh : ∀ a : Fin 11, h1536 a.val = colSize 1536 a.val := by decide
  have hg : g 1536 = 14 := by decide
  have cert : ColumnLowerCertificate 11 h1536 14 :=
    { potential := potential1536
      initial := initial1536
      step := by
        intro a ha s t hl
        exact steps1536 ⟨a,by omega⟩ s t hl
      terminal := terminal1536 }
  apply certificate_g1 (height := h1536) (w := 11) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_1536
end Erdos168G1.BaseCases
