import G1.BaseData.N32768
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial32768 : ∀ s : ColumnMask (h32768 0),
    potential32768 0 s ≤ maskCost s := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial32768
private theorem step32768_0 : ∀ s : ColumnMask (h32768 0),
    ∀ t : ColumnMask (h32768 1), ColumnLegal s t →
      potential32768 1 t ≤ potential32768 0 s + maskCost t := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step32768_0
private theorem step32768_1 : ∀ s : ColumnMask (h32768 1),
    ∀ t : ColumnMask (h32768 2), ColumnLegal s t →
      potential32768 2 t ≤ potential32768 1 s + maskCost t := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step32768_1
private theorem step32768_2 : ∀ s : ColumnMask (h32768 2),
    ∀ t : ColumnMask (h32768 3), ColumnLegal s t →
      potential32768 3 t ≤ potential32768 2 s + maskCost t := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step32768_2
private theorem step32768_3 : ∀ s : ColumnMask (h32768 3),
    ∀ t : ColumnMask (h32768 4), ColumnLegal s t →
      potential32768 4 t ≤ potential32768 3 s + maskCost t := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step32768_3
private theorem step32768_4 : ∀ s : ColumnMask (h32768 4),
    ∀ t : ColumnMask (h32768 5), ColumnLegal s t →
      potential32768 5 t ≤ potential32768 4 s + maskCost t := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step32768_4
private theorem step32768_5 : ∀ s : ColumnMask (h32768 5),
    ∀ t : ColumnMask (h32768 6), ColumnLegal s t →
      potential32768 6 t ≤ potential32768 5 s + maskCost t := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step32768_5
private theorem step32768_6 : ∀ s : ColumnMask (h32768 6),
    ∀ t : ColumnMask (h32768 7), ColumnLegal s t →
      potential32768 7 t ≤ potential32768 6 s + maskCost t := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step32768_6
private theorem step32768_7 : ∀ s : ColumnMask (h32768 7),
    ∀ t : ColumnMask (h32768 8), ColumnLegal s t →
      potential32768 8 t ≤ potential32768 7 s + maskCost t := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step32768_7
private theorem step32768_8 : ∀ s : ColumnMask (h32768 8),
    ∀ t : ColumnMask (h32768 9), ColumnLegal s t →
      potential32768 9 t ≤ potential32768 8 s + maskCost t := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step32768_8
private theorem step32768_9 : ∀ s : ColumnMask (h32768 9),
    ∀ t : ColumnMask (h32768 10), ColumnLegal s t →
      potential32768 10 t ≤ potential32768 9 s + maskCost t := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step32768_9
private theorem step32768_10 : ∀ s : ColumnMask (h32768 10),
    ∀ t : ColumnMask (h32768 11), ColumnLegal s t →
      potential32768 11 t ≤ potential32768 10 s + maskCost t := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step32768_10
private theorem step32768_11 : ∀ s : ColumnMask (h32768 11),
    ∀ t : ColumnMask (h32768 12), ColumnLegal s t →
      potential32768 12 t ≤ potential32768 11 s + maskCost t := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step32768_11
private theorem step32768_12 : ∀ s : ColumnMask (h32768 12),
    ∀ t : ColumnMask (h32768 13), ColumnLegal s t →
      potential32768 13 t ≤ potential32768 12 s + maskCost t := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step32768_12
private theorem step32768_13 : ∀ s : ColumnMask (h32768 13),
    ∀ t : ColumnMask (h32768 14), ColumnLegal s t →
      potential32768 14 t ≤ potential32768 13 s + maskCost t := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step32768_13
private theorem step32768_14 : ∀ s : ColumnMask (h32768 14),
    ∀ t : ColumnMask (h32768 15), ColumnLegal s t →
      potential32768 15 t ≤ potential32768 14 s + maskCost t := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step32768_14

private theorem steps32768 : ∀ a : Fin 15, ∀ s : ColumnMask (h32768 a.val),
    ∀ t : ColumnMask (h32768 (a.val+1)), ColumnLegal s t →
      potential32768 (a.val+1) t ≤ potential32768 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step32768_0
  · exact step32768_1
  · exact step32768_2
  · exact step32768_3
  · exact step32768_4
  · exact step32768_5
  · exact step32768_6
  · exact step32768_7
  · exact step32768_8
  · exact step32768_9
  · exact step32768_10
  · exact step32768_11
  · exact step32768_12
  · exact step32768_13
  · exact step32768_14

private theorem terminal32768 : ∀ s : ColumnMask (h32768 15),
    27 ≤ potential32768 15 s := by
  simp only [potential32768,numPotential32768,h32768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_32768 : G1At 32768 := by
  have hh : ∀ a : Fin 16, h32768 a.val = colSize 32768 a.val := by decide
  have hg : g 32768 = 27 := by decide
  have cert : ColumnLowerCertificate 16 h32768 27 :=
    { potential := potential32768
      initial := initial32768
      step := by
        intro a ha s t hl
        exact steps32768 ⟨a,by omega⟩ s t hl
      terminal := terminal32768 }
  apply certificate_g1 (height := h32768) (w := 16) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_32768
end Erdos168G1.BaseCases
