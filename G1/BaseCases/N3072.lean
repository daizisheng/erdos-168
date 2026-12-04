import G1.BaseData.N3072
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial3072 : ∀ s : ColumnMask (h3072 0),
    potential3072 0 s ≤ maskCost s := by
  simp only [potential3072,numPotential3072,h3072,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial3072
private theorem step3072_0 : ∀ s : ColumnMask (h3072 0),
    ∀ t : ColumnMask (h3072 1), ColumnLegal s t →
      potential3072 1 t ≤ potential3072 0 s + maskCost t := by
  simp only [potential3072,numPotential3072,h3072,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3072_0
private theorem step3072_1 : ∀ s : ColumnMask (h3072 1),
    ∀ t : ColumnMask (h3072 2), ColumnLegal s t →
      potential3072 2 t ≤ potential3072 1 s + maskCost t := by
  simp only [potential3072,numPotential3072,h3072,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3072_1
private theorem step3072_2 : ∀ s : ColumnMask (h3072 2),
    ∀ t : ColumnMask (h3072 3), ColumnLegal s t →
      potential3072 3 t ≤ potential3072 2 s + maskCost t := by
  simp only [potential3072,numPotential3072,h3072,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3072_2
private theorem step3072_3 : ∀ s : ColumnMask (h3072 3),
    ∀ t : ColumnMask (h3072 4), ColumnLegal s t →
      potential3072 4 t ≤ potential3072 3 s + maskCost t := by
  simp only [potential3072,numPotential3072,h3072,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3072_3
private theorem step3072_4 : ∀ s : ColumnMask (h3072 4),
    ∀ t : ColumnMask (h3072 5), ColumnLegal s t →
      potential3072 5 t ≤ potential3072 4 s + maskCost t := by
  simp only [potential3072,numPotential3072,h3072,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3072_4
private theorem step3072_5 : ∀ s : ColumnMask (h3072 5),
    ∀ t : ColumnMask (h3072 6), ColumnLegal s t →
      potential3072 6 t ≤ potential3072 5 s + maskCost t := by
  simp only [potential3072,numPotential3072,h3072,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3072_5
private theorem step3072_6 : ∀ s : ColumnMask (h3072 6),
    ∀ t : ColumnMask (h3072 7), ColumnLegal s t →
      potential3072 7 t ≤ potential3072 6 s + maskCost t := by
  simp only [potential3072,numPotential3072,h3072,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3072_6
private theorem step3072_7 : ∀ s : ColumnMask (h3072 7),
    ∀ t : ColumnMask (h3072 8), ColumnLegal s t →
      potential3072 8 t ≤ potential3072 7 s + maskCost t := by
  simp only [potential3072,numPotential3072,h3072,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3072_7
private theorem step3072_8 : ∀ s : ColumnMask (h3072 8),
    ∀ t : ColumnMask (h3072 9), ColumnLegal s t →
      potential3072 9 t ≤ potential3072 8 s + maskCost t := by
  simp only [potential3072,numPotential3072,h3072,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3072_8
private theorem step3072_9 : ∀ s : ColumnMask (h3072 9),
    ∀ t : ColumnMask (h3072 10), ColumnLegal s t →
      potential3072 10 t ≤ potential3072 9 s + maskCost t := by
  simp only [potential3072,numPotential3072,h3072,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3072_9
private theorem step3072_10 : ∀ s : ColumnMask (h3072 10),
    ∀ t : ColumnMask (h3072 11), ColumnLegal s t →
      potential3072 11 t ≤ potential3072 10 s + maskCost t := by
  simp only [potential3072,numPotential3072,h3072,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step3072_10

private theorem steps3072 : ∀ a : Fin 11, ∀ s : ColumnMask (h3072 a.val),
    ∀ t : ColumnMask (h3072 (a.val+1)), ColumnLegal s t →
      potential3072 (a.val+1) t ≤ potential3072 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step3072_0
  · exact step3072_1
  · exact step3072_2
  · exact step3072_3
  · exact step3072_4
  · exact step3072_5
  · exact step3072_6
  · exact step3072_7
  · exact step3072_8
  · exact step3072_9
  · exact step3072_10

private theorem terminal3072 : ∀ s : ColumnMask (h3072 11),
    17 ≤ potential3072 11 s := by
  simp only [potential3072,numPotential3072,h3072,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_3072 : G1At 3072 := by
  have hh : ∀ a : Fin 12, h3072 a.val = colSize 3072 a.val := by decide
  have hg : g 3072 = 17 := by decide
  have cert : ColumnLowerCertificate 12 h3072 17 :=
    { potential := potential3072
      initial := initial3072
      step := by
        intro a ha s t hl
        exact steps3072 ⟨a,by omega⟩ s t hl
      terminal := terminal3072 }
  apply certificate_g1 (height := h3072) (w := 12) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_3072
end Erdos168G1.BaseCases
