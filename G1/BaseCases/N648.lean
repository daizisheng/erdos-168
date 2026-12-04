import G1.BaseData.N648
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial648 : ∀ s : ColumnMask (h648 0),
    potential648 0 s ≤ maskCost s := by
  simp only [potential648,numPotential648,h648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial648
private theorem step648_0 : ∀ s : ColumnMask (h648 0),
    ∀ t : ColumnMask (h648 1), ColumnLegal s t →
      potential648 1 t ≤ potential648 0 s + maskCost t := by
  simp only [potential648,numPotential648,h648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step648_0
private theorem step648_1 : ∀ s : ColumnMask (h648 1),
    ∀ t : ColumnMask (h648 2), ColumnLegal s t →
      potential648 2 t ≤ potential648 1 s + maskCost t := by
  simp only [potential648,numPotential648,h648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step648_1
private theorem step648_2 : ∀ s : ColumnMask (h648 2),
    ∀ t : ColumnMask (h648 3), ColumnLegal s t →
      potential648 3 t ≤ potential648 2 s + maskCost t := by
  simp only [potential648,numPotential648,h648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step648_2
private theorem step648_3 : ∀ s : ColumnMask (h648 3),
    ∀ t : ColumnMask (h648 4), ColumnLegal s t →
      potential648 4 t ≤ potential648 3 s + maskCost t := by
  simp only [potential648,numPotential648,h648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step648_3
private theorem step648_4 : ∀ s : ColumnMask (h648 4),
    ∀ t : ColumnMask (h648 5), ColumnLegal s t →
      potential648 5 t ≤ potential648 4 s + maskCost t := by
  simp only [potential648,numPotential648,h648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step648_4
private theorem step648_5 : ∀ s : ColumnMask (h648 5),
    ∀ t : ColumnMask (h648 6), ColumnLegal s t →
      potential648 6 t ≤ potential648 5 s + maskCost t := by
  simp only [potential648,numPotential648,h648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step648_5
private theorem step648_6 : ∀ s : ColumnMask (h648 6),
    ∀ t : ColumnMask (h648 7), ColumnLegal s t →
      potential648 7 t ≤ potential648 6 s + maskCost t := by
  simp only [potential648,numPotential648,h648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step648_6
private theorem step648_7 : ∀ s : ColumnMask (h648 7),
    ∀ t : ColumnMask (h648 8), ColumnLegal s t →
      potential648 8 t ≤ potential648 7 s + maskCost t := by
  simp only [potential648,numPotential648,h648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step648_7
private theorem step648_8 : ∀ s : ColumnMask (h648 8),
    ∀ t : ColumnMask (h648 9), ColumnLegal s t →
      potential648 9 t ≤ potential648 8 s + maskCost t := by
  simp only [potential648,numPotential648,h648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step648_8

private theorem steps648 : ∀ a : Fin 9, ∀ s : ColumnMask (h648 a.val),
    ∀ t : ColumnMask (h648 (a.val+1)), ColumnLegal s t →
      potential648 (a.val+1) t ≤ potential648 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step648_0
  · exact step648_1
  · exact step648_2
  · exact step648_3
  · exact step648_4
  · exact step648_5
  · exact step648_6
  · exact step648_7
  · exact step648_8

private theorem terminal648 : ∀ s : ColumnMask (h648 9),
    11 ≤ potential648 9 s := by
  simp only [potential648,numPotential648,h648,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_648 : G1At 648 := by
  have hh : ∀ a : Fin 10, h648 a.val = colSize 648 a.val := by decide
  have hg : g 648 = 11 := by decide
  have cert : ColumnLowerCertificate 10 h648 11 :=
    { potential := potential648
      initial := initial648
      step := by
        intro a ha s t hl
        exact steps648 ⟨a,by omega⟩ s t hl
      terminal := terminal648 }
  apply certificate_g1 (height := h648) (w := 10) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_648
end Erdos168G1.BaseCases
