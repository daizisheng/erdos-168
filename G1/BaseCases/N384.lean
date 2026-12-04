import G1.BaseData.N384
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial384 : ∀ s : ColumnMask (h384 0),
    potential384 0 s ≤ maskCost s := by
  simp only [potential384,numPotential384,h384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial384
private theorem step384_0 : ∀ s : ColumnMask (h384 0),
    ∀ t : ColumnMask (h384 1), ColumnLegal s t →
      potential384 1 t ≤ potential384 0 s + maskCost t := by
  simp only [potential384,numPotential384,h384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step384_0
private theorem step384_1 : ∀ s : ColumnMask (h384 1),
    ∀ t : ColumnMask (h384 2), ColumnLegal s t →
      potential384 2 t ≤ potential384 1 s + maskCost t := by
  simp only [potential384,numPotential384,h384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step384_1
private theorem step384_2 : ∀ s : ColumnMask (h384 2),
    ∀ t : ColumnMask (h384 3), ColumnLegal s t →
      potential384 3 t ≤ potential384 2 s + maskCost t := by
  simp only [potential384,numPotential384,h384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step384_2
private theorem step384_3 : ∀ s : ColumnMask (h384 3),
    ∀ t : ColumnMask (h384 4), ColumnLegal s t →
      potential384 4 t ≤ potential384 3 s + maskCost t := by
  simp only [potential384,numPotential384,h384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step384_3
private theorem step384_4 : ∀ s : ColumnMask (h384 4),
    ∀ t : ColumnMask (h384 5), ColumnLegal s t →
      potential384 5 t ≤ potential384 4 s + maskCost t := by
  simp only [potential384,numPotential384,h384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step384_4
private theorem step384_5 : ∀ s : ColumnMask (h384 5),
    ∀ t : ColumnMask (h384 6), ColumnLegal s t →
      potential384 6 t ≤ potential384 5 s + maskCost t := by
  simp only [potential384,numPotential384,h384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step384_5
private theorem step384_6 : ∀ s : ColumnMask (h384 6),
    ∀ t : ColumnMask (h384 7), ColumnLegal s t →
      potential384 7 t ≤ potential384 6 s + maskCost t := by
  simp only [potential384,numPotential384,h384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step384_6
private theorem step384_7 : ∀ s : ColumnMask (h384 7),
    ∀ t : ColumnMask (h384 8), ColumnLegal s t →
      potential384 8 t ≤ potential384 7 s + maskCost t := by
  simp only [potential384,numPotential384,h384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step384_7

private theorem steps384 : ∀ a : Fin 8, ∀ s : ColumnMask (h384 a.val),
    ∀ t : ColumnMask (h384 (a.val+1)), ColumnLegal s t →
      potential384 (a.val+1) t ≤ potential384 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step384_0
  · exact step384_1
  · exact step384_2
  · exact step384_3
  · exact step384_4
  · exact step384_5
  · exact step384_6
  · exact step384_7

private theorem terminal384 : ∀ s : ColumnMask (h384 8),
    10 ≤ potential384 8 s := by
  simp only [potential384,numPotential384,h384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_384 : G1At 384 := by
  have hh : ∀ a : Fin 9, h384 a.val = colSize 384 a.val := by decide
  have hg : g 384 = 10 := by decide
  have cert : ColumnLowerCertificate 9 h384 10 :=
    { potential := potential384
      initial := initial384
      step := by
        intro a ha s t hl
        exact steps384 ⟨a,by omega⟩ s t hl
      terminal := terminal384 }
  apply certificate_g1 (height := h384) (w := 9) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_384
end Erdos168G1.BaseCases
