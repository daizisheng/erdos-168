import G1.BaseData.N1944
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial1944 : ∀ s : ColumnMask (h1944 0),
    potential1944 0 s ≤ maskCost s := by
  simp only [potential1944,numPotential1944,h1944,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial1944
private theorem step1944_0 : ∀ s : ColumnMask (h1944 0),
    ∀ t : ColumnMask (h1944 1), ColumnLegal s t →
      potential1944 1 t ≤ potential1944 0 s + maskCost t := by
  simp only [potential1944,numPotential1944,h1944,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1944_0
private theorem step1944_1 : ∀ s : ColumnMask (h1944 1),
    ∀ t : ColumnMask (h1944 2), ColumnLegal s t →
      potential1944 2 t ≤ potential1944 1 s + maskCost t := by
  simp only [potential1944,numPotential1944,h1944,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1944_1
private theorem step1944_2 : ∀ s : ColumnMask (h1944 2),
    ∀ t : ColumnMask (h1944 3), ColumnLegal s t →
      potential1944 3 t ≤ potential1944 2 s + maskCost t := by
  simp only [potential1944,numPotential1944,h1944,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1944_2
private theorem step1944_3 : ∀ s : ColumnMask (h1944 3),
    ∀ t : ColumnMask (h1944 4), ColumnLegal s t →
      potential1944 4 t ≤ potential1944 3 s + maskCost t := by
  simp only [potential1944,numPotential1944,h1944,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1944_3
private theorem step1944_4 : ∀ s : ColumnMask (h1944 4),
    ∀ t : ColumnMask (h1944 5), ColumnLegal s t →
      potential1944 5 t ≤ potential1944 4 s + maskCost t := by
  simp only [potential1944,numPotential1944,h1944,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1944_4
private theorem step1944_5 : ∀ s : ColumnMask (h1944 5),
    ∀ t : ColumnMask (h1944 6), ColumnLegal s t →
      potential1944 6 t ≤ potential1944 5 s + maskCost t := by
  simp only [potential1944,numPotential1944,h1944,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1944_5
private theorem step1944_6 : ∀ s : ColumnMask (h1944 6),
    ∀ t : ColumnMask (h1944 7), ColumnLegal s t →
      potential1944 7 t ≤ potential1944 6 s + maskCost t := by
  simp only [potential1944,numPotential1944,h1944,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1944_6
private theorem step1944_7 : ∀ s : ColumnMask (h1944 7),
    ∀ t : ColumnMask (h1944 8), ColumnLegal s t →
      potential1944 8 t ≤ potential1944 7 s + maskCost t := by
  simp only [potential1944,numPotential1944,h1944,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1944_7
private theorem step1944_8 : ∀ s : ColumnMask (h1944 8),
    ∀ t : ColumnMask (h1944 9), ColumnLegal s t →
      potential1944 9 t ≤ potential1944 8 s + maskCost t := by
  simp only [potential1944,numPotential1944,h1944,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1944_8
private theorem step1944_9 : ∀ s : ColumnMask (h1944 9),
    ∀ t : ColumnMask (h1944 10), ColumnLegal s t →
      potential1944 10 t ≤ potential1944 9 s + maskCost t := by
  simp only [potential1944,numPotential1944,h1944,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step1944_9

private theorem steps1944 : ∀ a : Fin 10, ∀ s : ColumnMask (h1944 a.val),
    ∀ t : ColumnMask (h1944 (a.val+1)), ColumnLegal s t →
      potential1944 (a.val+1) t ≤ potential1944 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step1944_0
  · exact step1944_1
  · exact step1944_2
  · exact step1944_3
  · exact step1944_4
  · exact step1944_5
  · exact step1944_6
  · exact step1944_7
  · exact step1944_8
  · exact step1944_9

private theorem terminal1944 : ∀ s : ColumnMask (h1944 10),
    15 ≤ potential1944 10 s := by
  simp only [potential1944,numPotential1944,h1944,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_1944 : G1At 1944 := by
  have hh : ∀ a : Fin 11, h1944 a.val = colSize 1944 a.val := by decide
  have hg : g 1944 = 15 := by decide
  have cert : ColumnLowerCertificate 11 h1944 15 :=
    { potential := potential1944
      initial := initial1944
      step := by
        intro a ha s t hl
        exact steps1944 ⟨a,by omega⟩ s t hl
      terminal := terminal1944 }
  apply certificate_g1 (height := h1944) (w := 11) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_1944
end Erdos168G1.BaseCases
