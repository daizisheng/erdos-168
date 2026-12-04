import G1.BaseData.N729
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial729 : ∀ s : ColumnMask (h729 0),
    potential729 0 s ≤ maskCost s := by
  simp only [potential729,numPotential729,h729,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial729
private theorem step729_0 : ∀ s : ColumnMask (h729 0),
    ∀ t : ColumnMask (h729 1), ColumnLegal s t →
      potential729 1 t ≤ potential729 0 s + maskCost t := by
  simp only [potential729,numPotential729,h729,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step729_0
private theorem step729_1 : ∀ s : ColumnMask (h729 1),
    ∀ t : ColumnMask (h729 2), ColumnLegal s t →
      potential729 2 t ≤ potential729 1 s + maskCost t := by
  simp only [potential729,numPotential729,h729,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step729_1
private theorem step729_2 : ∀ s : ColumnMask (h729 2),
    ∀ t : ColumnMask (h729 3), ColumnLegal s t →
      potential729 3 t ≤ potential729 2 s + maskCost t := by
  simp only [potential729,numPotential729,h729,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step729_2
private theorem step729_3 : ∀ s : ColumnMask (h729 3),
    ∀ t : ColumnMask (h729 4), ColumnLegal s t →
      potential729 4 t ≤ potential729 3 s + maskCost t := by
  simp only [potential729,numPotential729,h729,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step729_3
private theorem step729_4 : ∀ s : ColumnMask (h729 4),
    ∀ t : ColumnMask (h729 5), ColumnLegal s t →
      potential729 5 t ≤ potential729 4 s + maskCost t := by
  simp only [potential729,numPotential729,h729,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step729_4
private theorem step729_5 : ∀ s : ColumnMask (h729 5),
    ∀ t : ColumnMask (h729 6), ColumnLegal s t →
      potential729 6 t ≤ potential729 5 s + maskCost t := by
  simp only [potential729,numPotential729,h729,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step729_5
private theorem step729_6 : ∀ s : ColumnMask (h729 6),
    ∀ t : ColumnMask (h729 7), ColumnLegal s t →
      potential729 7 t ≤ potential729 6 s + maskCost t := by
  simp only [potential729,numPotential729,h729,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step729_6
private theorem step729_7 : ∀ s : ColumnMask (h729 7),
    ∀ t : ColumnMask (h729 8), ColumnLegal s t →
      potential729 8 t ≤ potential729 7 s + maskCost t := by
  simp only [potential729,numPotential729,h729,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step729_7
private theorem step729_8 : ∀ s : ColumnMask (h729 8),
    ∀ t : ColumnMask (h729 9), ColumnLegal s t →
      potential729 9 t ≤ potential729 8 s + maskCost t := by
  simp only [potential729,numPotential729,h729,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step729_8

private theorem steps729 : ∀ a : Fin 9, ∀ s : ColumnMask (h729 a.val),
    ∀ t : ColumnMask (h729 (a.val+1)), ColumnLegal s t →
      potential729 (a.val+1) t ≤ potential729 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step729_0
  · exact step729_1
  · exact step729_2
  · exact step729_3
  · exact step729_4
  · exact step729_5
  · exact step729_6
  · exact step729_7
  · exact step729_8

private theorem terminal729 : ∀ s : ColumnMask (h729 9),
    12 ≤ potential729 9 s := by
  simp only [potential729,numPotential729,h729,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_729 : G1At 729 := by
  have hh : ∀ a : Fin 10, h729 a.val = colSize 729 a.val := by decide
  have hg : g 729 = 12 := by decide
  have cert : ColumnLowerCertificate 10 h729 12 :=
    { potential := potential729
      initial := initial729
      step := by
        intro a ha s t hl
        exact steps729 ⟨a,by omega⟩ s t hl
      terminal := terminal729 }
  apply certificate_g1 (height := h729) (w := 10) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_729
end Erdos168G1.BaseCases
