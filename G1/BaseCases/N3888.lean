import G1.BaseData.N3888
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial3888 : ∀ s : ColumnMask (h3888 0),
    potential3888 0 s ≤ maskCost s := by
  simp only [potential3888,numPotential3888,h3888,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial3888
private theorem step3888_0 : ∀ s : ColumnMask (h3888 0),
    ∀ t : ColumnMask (h3888 1), ColumnLegal s t →
      potential3888 1 t ≤ potential3888 0 s + maskCost t := by
  simp only [potential3888,numPotential3888,h3888,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3888_0
private theorem step3888_1 : ∀ s : ColumnMask (h3888 1),
    ∀ t : ColumnMask (h3888 2), ColumnLegal s t →
      potential3888 2 t ≤ potential3888 1 s + maskCost t := by
  simp only [potential3888,numPotential3888,h3888,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3888_1
private theorem step3888_2 : ∀ s : ColumnMask (h3888 2),
    ∀ t : ColumnMask (h3888 3), ColumnLegal s t →
      potential3888 3 t ≤ potential3888 2 s + maskCost t := by
  simp only [potential3888,numPotential3888,h3888,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3888_2
private theorem step3888_3 : ∀ s : ColumnMask (h3888 3),
    ∀ t : ColumnMask (h3888 4), ColumnLegal s t →
      potential3888 4 t ≤ potential3888 3 s + maskCost t := by
  simp only [potential3888,numPotential3888,h3888,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3888_3
private theorem step3888_4 : ∀ s : ColumnMask (h3888 4),
    ∀ t : ColumnMask (h3888 5), ColumnLegal s t →
      potential3888 5 t ≤ potential3888 4 s + maskCost t := by
  simp only [potential3888,numPotential3888,h3888,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3888_4
private theorem step3888_5 : ∀ s : ColumnMask (h3888 5),
    ∀ t : ColumnMask (h3888 6), ColumnLegal s t →
      potential3888 6 t ≤ potential3888 5 s + maskCost t := by
  simp only [potential3888,numPotential3888,h3888,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3888_5
private theorem step3888_6 : ∀ s : ColumnMask (h3888 6),
    ∀ t : ColumnMask (h3888 7), ColumnLegal s t →
      potential3888 7 t ≤ potential3888 6 s + maskCost t := by
  simp only [potential3888,numPotential3888,h3888,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3888_6
private theorem step3888_7 : ∀ s : ColumnMask (h3888 7),
    ∀ t : ColumnMask (h3888 8), ColumnLegal s t →
      potential3888 8 t ≤ potential3888 7 s + maskCost t := by
  simp only [potential3888,numPotential3888,h3888,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3888_7
private theorem step3888_8 : ∀ s : ColumnMask (h3888 8),
    ∀ t : ColumnMask (h3888 9), ColumnLegal s t →
      potential3888 9 t ≤ potential3888 8 s + maskCost t := by
  simp only [potential3888,numPotential3888,h3888,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3888_8
private theorem step3888_9 : ∀ s : ColumnMask (h3888 9),
    ∀ t : ColumnMask (h3888 10), ColumnLegal s t →
      potential3888 10 t ≤ potential3888 9 s + maskCost t := by
  simp only [potential3888,numPotential3888,h3888,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3888_9
private theorem step3888_10 : ∀ s : ColumnMask (h3888 10),
    ∀ t : ColumnMask (h3888 11), ColumnLegal s t →
      potential3888 11 t ≤ potential3888 10 s + maskCost t := by
  simp only [potential3888,numPotential3888,h3888,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3888_10

private theorem steps3888 : ∀ a : Fin 11, ∀ s : ColumnMask (h3888 a.val),
    ∀ t : ColumnMask (h3888 (a.val+1)), ColumnLegal s t →
      potential3888 (a.val+1) t ≤ potential3888 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step3888_0
  · exact step3888_1
  · exact step3888_2
  · exact step3888_3
  · exact step3888_4
  · exact step3888_5
  · exact step3888_6
  · exact step3888_7
  · exact step3888_8
  · exact step3888_9
  · exact step3888_10

private theorem terminal3888 : ∀ s : ColumnMask (h3888 11),
    18 ≤ potential3888 11 s := by
  simp only [potential3888,numPotential3888,h3888,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_3888 : G1At 3888 := by
  have hh : ∀ a : Fin 12, h3888 a.val = colSize 3888 a.val := by decide
  have hg : g 3888 = 18 := by decide
  have cert : ColumnLowerCertificate 12 h3888 18 :=
    { potential := potential3888
      initial := initial3888
      step := by
        intro a ha s t hl
        exact steps3888 ⟨a,by omega⟩ s t hl
      terminal := terminal3888 }
  apply certificate_g1 (height := h3888) (w := 12) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_3888
end Erdos168G1.BaseCases
