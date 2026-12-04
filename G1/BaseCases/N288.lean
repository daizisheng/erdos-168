import G1.BaseData.N288
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial288 : ∀ s : ColumnMask (h288 0),
    potential288 0 s ≤ maskCost s := by
  simp only [potential288,numPotential288,h288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial288
private theorem step288_0 : ∀ s : ColumnMask (h288 0),
    ∀ t : ColumnMask (h288 1), ColumnLegal s t →
      potential288 1 t ≤ potential288 0 s + maskCost t := by
  simp only [potential288,numPotential288,h288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step288_0
private theorem step288_1 : ∀ s : ColumnMask (h288 1),
    ∀ t : ColumnMask (h288 2), ColumnLegal s t →
      potential288 2 t ≤ potential288 1 s + maskCost t := by
  simp only [potential288,numPotential288,h288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step288_1
private theorem step288_2 : ∀ s : ColumnMask (h288 2),
    ∀ t : ColumnMask (h288 3), ColumnLegal s t →
      potential288 3 t ≤ potential288 2 s + maskCost t := by
  simp only [potential288,numPotential288,h288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step288_2
private theorem step288_3 : ∀ s : ColumnMask (h288 3),
    ∀ t : ColumnMask (h288 4), ColumnLegal s t →
      potential288 4 t ≤ potential288 3 s + maskCost t := by
  simp only [potential288,numPotential288,h288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step288_3
private theorem step288_4 : ∀ s : ColumnMask (h288 4),
    ∀ t : ColumnMask (h288 5), ColumnLegal s t →
      potential288 5 t ≤ potential288 4 s + maskCost t := by
  simp only [potential288,numPotential288,h288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step288_4
private theorem step288_5 : ∀ s : ColumnMask (h288 5),
    ∀ t : ColumnMask (h288 6), ColumnLegal s t →
      potential288 6 t ≤ potential288 5 s + maskCost t := by
  simp only [potential288,numPotential288,h288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step288_5
private theorem step288_6 : ∀ s : ColumnMask (h288 6),
    ∀ t : ColumnMask (h288 7), ColumnLegal s t →
      potential288 7 t ≤ potential288 6 s + maskCost t := by
  simp only [potential288,numPotential288,h288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step288_6
private theorem step288_7 : ∀ s : ColumnMask (h288 7),
    ∀ t : ColumnMask (h288 8), ColumnLegal s t →
      potential288 8 t ≤ potential288 7 s + maskCost t := by
  simp only [potential288,numPotential288,h288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step288_7

private theorem steps288 : ∀ a : Fin 8, ∀ s : ColumnMask (h288 a.val),
    ∀ t : ColumnMask (h288 (a.val+1)), ColumnLegal s t →
      potential288 (a.val+1) t ≤ potential288 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step288_0
  · exact step288_1
  · exact step288_2
  · exact step288_3
  · exact step288_4
  · exact step288_5
  · exact step288_6
  · exact step288_7

private theorem terminal288 : ∀ s : ColumnMask (h288 8),
    9 ≤ potential288 8 s := by
  simp only [potential288,numPotential288,h288,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_288 : G1At 288 := by
  have hh : ∀ a : Fin 9, h288 a.val = colSize 288 a.val := by decide
  have hg : g 288 = 9 := by decide
  have cert : ColumnLowerCertificate 9 h288 9 :=
    { potential := potential288
      initial := initial288
      step := by
        intro a ha s t hl
        exact steps288 ⟨a,by omega⟩ s t hl
      terminal := terminal288 }
  apply certificate_g1 (height := h288) (w := 9) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_288
end Erdos168G1.BaseCases
