import G1.BaseData.N31104
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial31104 : ∀ s : ColumnMask (h31104 0),
    potential31104 0 s ≤ maskCost s := by
  simp only [potential31104,numPotential31104,h31104,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial31104
private theorem step31104_0 : ∀ s : ColumnMask (h31104 0),
    ∀ t : ColumnMask (h31104 1), ColumnLegal s t →
      potential31104 1 t ≤ potential31104 0 s + maskCost t := by
  simp only [potential31104,numPotential31104,h31104,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step31104_0
private theorem step31104_1 : ∀ s : ColumnMask (h31104 1),
    ∀ t : ColumnMask (h31104 2), ColumnLegal s t →
      potential31104 2 t ≤ potential31104 1 s + maskCost t := by
  simp only [potential31104,numPotential31104,h31104,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step31104_1
private theorem step31104_2 : ∀ s : ColumnMask (h31104 2),
    ∀ t : ColumnMask (h31104 3), ColumnLegal s t →
      potential31104 3 t ≤ potential31104 2 s + maskCost t := by
  simp only [potential31104,numPotential31104,h31104,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step31104_2
private theorem step31104_3 : ∀ s : ColumnMask (h31104 3),
    ∀ t : ColumnMask (h31104 4), ColumnLegal s t →
      potential31104 4 t ≤ potential31104 3 s + maskCost t := by
  simp only [potential31104,numPotential31104,h31104,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step31104_3
private theorem step31104_4 : ∀ s : ColumnMask (h31104 4),
    ∀ t : ColumnMask (h31104 5), ColumnLegal s t →
      potential31104 5 t ≤ potential31104 4 s + maskCost t := by
  simp only [potential31104,numPotential31104,h31104,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step31104_4
private theorem step31104_5 : ∀ s : ColumnMask (h31104 5),
    ∀ t : ColumnMask (h31104 6), ColumnLegal s t →
      potential31104 6 t ≤ potential31104 5 s + maskCost t := by
  simp only [potential31104,numPotential31104,h31104,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step31104_5
private theorem step31104_6 : ∀ s : ColumnMask (h31104 6),
    ∀ t : ColumnMask (h31104 7), ColumnLegal s t →
      potential31104 7 t ≤ potential31104 6 s + maskCost t := by
  simp only [potential31104,numPotential31104,h31104,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step31104_6
private theorem step31104_7 : ∀ s : ColumnMask (h31104 7),
    ∀ t : ColumnMask (h31104 8), ColumnLegal s t →
      potential31104 8 t ≤ potential31104 7 s + maskCost t := by
  simp only [potential31104,numPotential31104,h31104,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step31104_7
private theorem step31104_8 : ∀ s : ColumnMask (h31104 8),
    ∀ t : ColumnMask (h31104 9), ColumnLegal s t →
      potential31104 9 t ≤ potential31104 8 s + maskCost t := by
  simp only [potential31104,numPotential31104,h31104,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step31104_8
private theorem step31104_9 : ∀ s : ColumnMask (h31104 9),
    ∀ t : ColumnMask (h31104 10), ColumnLegal s t →
      potential31104 10 t ≤ potential31104 9 s + maskCost t := by
  simp only [potential31104,numPotential31104,h31104,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step31104_9
private theorem step31104_10 : ∀ s : ColumnMask (h31104 10),
    ∀ t : ColumnMask (h31104 11), ColumnLegal s t →
      potential31104 11 t ≤ potential31104 10 s + maskCost t := by
  simp only [potential31104,numPotential31104,h31104,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step31104_10
private theorem step31104_11 : ∀ s : ColumnMask (h31104 11),
    ∀ t : ColumnMask (h31104 12), ColumnLegal s t →
      potential31104 12 t ≤ potential31104 11 s + maskCost t := by
  simp only [potential31104,numPotential31104,h31104,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step31104_11
private theorem step31104_12 : ∀ s : ColumnMask (h31104 12),
    ∀ t : ColumnMask (h31104 13), ColumnLegal s t →
      potential31104 13 t ≤ potential31104 12 s + maskCost t := by
  simp only [potential31104,numPotential31104,h31104,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step31104_12
private theorem step31104_13 : ∀ s : ColumnMask (h31104 13),
    ∀ t : ColumnMask (h31104 14), ColumnLegal s t →
      potential31104 14 t ≤ potential31104 13 s + maskCost t := by
  simp only [potential31104,numPotential31104,h31104,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step31104_13

private theorem steps31104 : ∀ a : Fin 14, ∀ s : ColumnMask (h31104 a.val),
    ∀ t : ColumnMask (h31104 (a.val+1)), ColumnLegal s t →
      potential31104 (a.val+1) t ≤ potential31104 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step31104_0
  · exact step31104_1
  · exact step31104_2
  · exact step31104_3
  · exact step31104_4
  · exact step31104_5
  · exact step31104_6
  · exact step31104_7
  · exact step31104_8
  · exact step31104_9
  · exact step31104_10
  · exact step31104_11
  · exact step31104_12
  · exact step31104_13

private theorem terminal31104 : ∀ s : ColumnMask (h31104 14),
    27 ≤ potential31104 14 s := by
  simp only [potential31104,numPotential31104,h31104,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_31104 : G1At 31104 := by
  have hh : ∀ a : Fin 15, h31104 a.val = colSize 31104 a.val := by decide
  have hg : g 31104 = 27 := by decide
  have cert : ColumnLowerCertificate 15 h31104 27 :=
    { potential := potential31104
      initial := initial31104
      step := by
        intro a ha s t hl
        exact steps31104 ⟨a,by omega⟩ s t hl
      terminal := terminal31104 }
  apply certificate_g1 (height := h31104) (w := 15) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_31104
end Erdos168G1.BaseCases
