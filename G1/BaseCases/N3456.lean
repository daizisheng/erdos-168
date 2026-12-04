import G1.BaseData.N3456
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial3456 : ∀ s : ColumnMask (h3456 0),
    potential3456 0 s ≤ maskCost s := by
  simp only [potential3456,numPotential3456,h3456,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial3456
private theorem step3456_0 : ∀ s : ColumnMask (h3456 0),
    ∀ t : ColumnMask (h3456 1), ColumnLegal s t →
      potential3456 1 t ≤ potential3456 0 s + maskCost t := by
  simp only [potential3456,numPotential3456,h3456,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3456_0
private theorem step3456_1 : ∀ s : ColumnMask (h3456 1),
    ∀ t : ColumnMask (h3456 2), ColumnLegal s t →
      potential3456 2 t ≤ potential3456 1 s + maskCost t := by
  simp only [potential3456,numPotential3456,h3456,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3456_1
private theorem step3456_2 : ∀ s : ColumnMask (h3456 2),
    ∀ t : ColumnMask (h3456 3), ColumnLegal s t →
      potential3456 3 t ≤ potential3456 2 s + maskCost t := by
  simp only [potential3456,numPotential3456,h3456,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3456_2
private theorem step3456_3 : ∀ s : ColumnMask (h3456 3),
    ∀ t : ColumnMask (h3456 4), ColumnLegal s t →
      potential3456 4 t ≤ potential3456 3 s + maskCost t := by
  simp only [potential3456,numPotential3456,h3456,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3456_3
private theorem step3456_4 : ∀ s : ColumnMask (h3456 4),
    ∀ t : ColumnMask (h3456 5), ColumnLegal s t →
      potential3456 5 t ≤ potential3456 4 s + maskCost t := by
  simp only [potential3456,numPotential3456,h3456,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3456_4
private theorem step3456_5 : ∀ s : ColumnMask (h3456 5),
    ∀ t : ColumnMask (h3456 6), ColumnLegal s t →
      potential3456 6 t ≤ potential3456 5 s + maskCost t := by
  simp only [potential3456,numPotential3456,h3456,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3456_5
private theorem step3456_6 : ∀ s : ColumnMask (h3456 6),
    ∀ t : ColumnMask (h3456 7), ColumnLegal s t →
      potential3456 7 t ≤ potential3456 6 s + maskCost t := by
  simp only [potential3456,numPotential3456,h3456,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3456_6
private theorem step3456_7 : ∀ s : ColumnMask (h3456 7),
    ∀ t : ColumnMask (h3456 8), ColumnLegal s t →
      potential3456 8 t ≤ potential3456 7 s + maskCost t := by
  simp only [potential3456,numPotential3456,h3456,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3456_7
private theorem step3456_8 : ∀ s : ColumnMask (h3456 8),
    ∀ t : ColumnMask (h3456 9), ColumnLegal s t →
      potential3456 9 t ≤ potential3456 8 s + maskCost t := by
  simp only [potential3456,numPotential3456,h3456,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3456_8
private theorem step3456_9 : ∀ s : ColumnMask (h3456 9),
    ∀ t : ColumnMask (h3456 10), ColumnLegal s t →
      potential3456 10 t ≤ potential3456 9 s + maskCost t := by
  simp only [potential3456,numPotential3456,h3456,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3456_9
private theorem step3456_10 : ∀ s : ColumnMask (h3456 10),
    ∀ t : ColumnMask (h3456 11), ColumnLegal s t →
      potential3456 11 t ≤ potential3456 10 s + maskCost t := by
  simp only [potential3456,numPotential3456,h3456,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3456_10

private theorem steps3456 : ∀ a : Fin 11, ∀ s : ColumnMask (h3456 a.val),
    ∀ t : ColumnMask (h3456 (a.val+1)), ColumnLegal s t →
      potential3456 (a.val+1) t ≤ potential3456 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step3456_0
  · exact step3456_1
  · exact step3456_2
  · exact step3456_3
  · exact step3456_4
  · exact step3456_5
  · exact step3456_6
  · exact step3456_7
  · exact step3456_8
  · exact step3456_9
  · exact step3456_10

private theorem terminal3456 : ∀ s : ColumnMask (h3456 11),
    18 ≤ potential3456 11 s := by
  simp only [potential3456,numPotential3456,h3456,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_3456 : G1At 3456 := by
  have hh : ∀ a : Fin 12, h3456 a.val = colSize 3456 a.val := by decide
  have hg : g 3456 = 18 := by decide
  have cert : ColumnLowerCertificate 12 h3456 18 :=
    { potential := potential3456
      initial := initial3456
      step := by
        intro a ha s t hl
        exact steps3456 ⟨a,by omega⟩ s t hl
      terminal := terminal3456 }
  apply certificate_g1 (height := h3456) (w := 12) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_3456
end Erdos168G1.BaseCases
