import G1.BaseData.N46656
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial46656 : ∀ s : ColumnMask (h46656 0),
    potential46656 0 s ≤ maskCost s := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial46656
private theorem step46656_0 : ∀ s : ColumnMask (h46656 0),
    ∀ t : ColumnMask (h46656 1), ColumnLegal s t →
      potential46656 1 t ≤ potential46656 0 s + maskCost t := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step46656_0
private theorem step46656_1 : ∀ s : ColumnMask (h46656 1),
    ∀ t : ColumnMask (h46656 2), ColumnLegal s t →
      potential46656 2 t ≤ potential46656 1 s + maskCost t := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step46656_1
private theorem step46656_2 : ∀ s : ColumnMask (h46656 2),
    ∀ t : ColumnMask (h46656 3), ColumnLegal s t →
      potential46656 3 t ≤ potential46656 2 s + maskCost t := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step46656_2
private theorem step46656_3 : ∀ s : ColumnMask (h46656 3),
    ∀ t : ColumnMask (h46656 4), ColumnLegal s t →
      potential46656 4 t ≤ potential46656 3 s + maskCost t := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step46656_3
private theorem step46656_4 : ∀ s : ColumnMask (h46656 4),
    ∀ t : ColumnMask (h46656 5), ColumnLegal s t →
      potential46656 5 t ≤ potential46656 4 s + maskCost t := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step46656_4
private theorem step46656_5 : ∀ s : ColumnMask (h46656 5),
    ∀ t : ColumnMask (h46656 6), ColumnLegal s t →
      potential46656 6 t ≤ potential46656 5 s + maskCost t := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step46656_5
private theorem step46656_6 : ∀ s : ColumnMask (h46656 6),
    ∀ t : ColumnMask (h46656 7), ColumnLegal s t →
      potential46656 7 t ≤ potential46656 6 s + maskCost t := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step46656_6
private theorem step46656_7 : ∀ s : ColumnMask (h46656 7),
    ∀ t : ColumnMask (h46656 8), ColumnLegal s t →
      potential46656 8 t ≤ potential46656 7 s + maskCost t := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step46656_7
private theorem step46656_8 : ∀ s : ColumnMask (h46656 8),
    ∀ t : ColumnMask (h46656 9), ColumnLegal s t →
      potential46656 9 t ≤ potential46656 8 s + maskCost t := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step46656_8
private theorem step46656_9 : ∀ s : ColumnMask (h46656 9),
    ∀ t : ColumnMask (h46656 10), ColumnLegal s t →
      potential46656 10 t ≤ potential46656 9 s + maskCost t := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step46656_9
private theorem step46656_10 : ∀ s : ColumnMask (h46656 10),
    ∀ t : ColumnMask (h46656 11), ColumnLegal s t →
      potential46656 11 t ≤ potential46656 10 s + maskCost t := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step46656_10
private theorem step46656_11 : ∀ s : ColumnMask (h46656 11),
    ∀ t : ColumnMask (h46656 12), ColumnLegal s t →
      potential46656 12 t ≤ potential46656 11 s + maskCost t := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step46656_11
private theorem step46656_12 : ∀ s : ColumnMask (h46656 12),
    ∀ t : ColumnMask (h46656 13), ColumnLegal s t →
      potential46656 13 t ≤ potential46656 12 s + maskCost t := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step46656_12
private theorem step46656_13 : ∀ s : ColumnMask (h46656 13),
    ∀ t : ColumnMask (h46656 14), ColumnLegal s t →
      potential46656 14 t ≤ potential46656 13 s + maskCost t := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step46656_13
private theorem step46656_14 : ∀ s : ColumnMask (h46656 14),
    ∀ t : ColumnMask (h46656 15), ColumnLegal s t →
      potential46656 15 t ≤ potential46656 14 s + maskCost t := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step46656_14

private theorem steps46656 : ∀ a : Fin 15, ∀ s : ColumnMask (h46656 a.val),
    ∀ t : ColumnMask (h46656 (a.val+1)), ColumnLegal s t →
      potential46656 (a.val+1) t ≤ potential46656 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step46656_0
  · exact step46656_1
  · exact step46656_2
  · exact step46656_3
  · exact step46656_4
  · exact step46656_5
  · exact step46656_6
  · exact step46656_7
  · exact step46656_8
  · exact step46656_9
  · exact step46656_10
  · exact step46656_11
  · exact step46656_12
  · exact step46656_13
  · exact step46656_14

private theorem terminal46656 : ∀ s : ColumnMask (h46656 15),
    29 ≤ potential46656 15 s := by
  simp only [potential46656,numPotential46656,h46656,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_46656 : G1At 46656 := by
  have hh : ∀ a : Fin 16, h46656 a.val = colSize 46656 a.val := by decide
  have hg : g 46656 = 29 := by decide
  have cert : ColumnLowerCertificate 16 h46656 29 :=
    { potential := potential46656
      initial := initial46656
      step := by
        intro a ha s t hl
        exact steps46656 ⟨a,by omega⟩ s t hl
      terminal := terminal46656 }
  apply certificate_g1 (height := h46656) (w := 16) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_46656
end Erdos168G1.BaseCases
