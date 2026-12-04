import G1.BaseData.N36864
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial36864 : ∀ s : ColumnMask (h36864 0),
    potential36864 0 s ≤ maskCost s := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial36864
private theorem step36864_0 : ∀ s : ColumnMask (h36864 0),
    ∀ t : ColumnMask (h36864 1), ColumnLegal s t →
      potential36864 1 t ≤ potential36864 0 s + maskCost t := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step36864_0
private theorem step36864_1 : ∀ s : ColumnMask (h36864 1),
    ∀ t : ColumnMask (h36864 2), ColumnLegal s t →
      potential36864 2 t ≤ potential36864 1 s + maskCost t := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step36864_1
private theorem step36864_2 : ∀ s : ColumnMask (h36864 2),
    ∀ t : ColumnMask (h36864 3), ColumnLegal s t →
      potential36864 3 t ≤ potential36864 2 s + maskCost t := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step36864_2
private theorem step36864_3 : ∀ s : ColumnMask (h36864 3),
    ∀ t : ColumnMask (h36864 4), ColumnLegal s t →
      potential36864 4 t ≤ potential36864 3 s + maskCost t := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step36864_3
private theorem step36864_4 : ∀ s : ColumnMask (h36864 4),
    ∀ t : ColumnMask (h36864 5), ColumnLegal s t →
      potential36864 5 t ≤ potential36864 4 s + maskCost t := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step36864_4
private theorem step36864_5 : ∀ s : ColumnMask (h36864 5),
    ∀ t : ColumnMask (h36864 6), ColumnLegal s t →
      potential36864 6 t ≤ potential36864 5 s + maskCost t := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step36864_5
private theorem step36864_6 : ∀ s : ColumnMask (h36864 6),
    ∀ t : ColumnMask (h36864 7), ColumnLegal s t →
      potential36864 7 t ≤ potential36864 6 s + maskCost t := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step36864_6
private theorem step36864_7 : ∀ s : ColumnMask (h36864 7),
    ∀ t : ColumnMask (h36864 8), ColumnLegal s t →
      potential36864 8 t ≤ potential36864 7 s + maskCost t := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step36864_7
private theorem step36864_8 : ∀ s : ColumnMask (h36864 8),
    ∀ t : ColumnMask (h36864 9), ColumnLegal s t →
      potential36864 9 t ≤ potential36864 8 s + maskCost t := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step36864_8
private theorem step36864_9 : ∀ s : ColumnMask (h36864 9),
    ∀ t : ColumnMask (h36864 10), ColumnLegal s t →
      potential36864 10 t ≤ potential36864 9 s + maskCost t := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step36864_9
private theorem step36864_10 : ∀ s : ColumnMask (h36864 10),
    ∀ t : ColumnMask (h36864 11), ColumnLegal s t →
      potential36864 11 t ≤ potential36864 10 s + maskCost t := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step36864_10
private theorem step36864_11 : ∀ s : ColumnMask (h36864 11),
    ∀ t : ColumnMask (h36864 12), ColumnLegal s t →
      potential36864 12 t ≤ potential36864 11 s + maskCost t := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step36864_11
private theorem step36864_12 : ∀ s : ColumnMask (h36864 12),
    ∀ t : ColumnMask (h36864 13), ColumnLegal s t →
      potential36864 13 t ≤ potential36864 12 s + maskCost t := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step36864_12
private theorem step36864_13 : ∀ s : ColumnMask (h36864 13),
    ∀ t : ColumnMask (h36864 14), ColumnLegal s t →
      potential36864 14 t ≤ potential36864 13 s + maskCost t := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step36864_13
private theorem step36864_14 : ∀ s : ColumnMask (h36864 14),
    ∀ t : ColumnMask (h36864 15), ColumnLegal s t →
      potential36864 15 t ≤ potential36864 14 s + maskCost t := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step36864_14

private theorem steps36864 : ∀ a : Fin 15, ∀ s : ColumnMask (h36864 a.val),
    ∀ t : ColumnMask (h36864 (a.val+1)), ColumnLegal s t →
      potential36864 (a.val+1) t ≤ potential36864 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step36864_0
  · exact step36864_1
  · exact step36864_2
  · exact step36864_3
  · exact step36864_4
  · exact step36864_5
  · exact step36864_6
  · exact step36864_7
  · exact step36864_8
  · exact step36864_9
  · exact step36864_10
  · exact step36864_11
  · exact step36864_12
  · exact step36864_13
  · exact step36864_14

private theorem terminal36864 : ∀ s : ColumnMask (h36864 15),
    28 ≤ potential36864 15 s := by
  simp only [potential36864,numPotential36864,h36864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_36864 : G1At 36864 := by
  have hh : ∀ a : Fin 16, h36864 a.val = colSize 36864 a.val := by decide
  have hg : g 36864 = 28 := by decide
  have cert : ColumnLowerCertificate 16 h36864 28 :=
    { potential := potential36864
      initial := initial36864
      step := by
        intro a ha s t hl
        exact steps36864 ⟨a,by omega⟩ s t hl
      terminal := terminal36864 }
  apply certificate_g1 (height := h36864) (w := 16) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_36864
end Erdos168G1.BaseCases
