import G1.BaseData.N486
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial486 : ∀ s : ColumnMask (h486 0),
    potential486 0 s ≤ maskCost s := by
  simp only [potential486,numPotential486,h486,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial486
private theorem step486_0 : ∀ s : ColumnMask (h486 0),
    ∀ t : ColumnMask (h486 1), ColumnLegal s t →
      potential486 1 t ≤ potential486 0 s + maskCost t := by
  simp only [potential486,numPotential486,h486,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step486_0
private theorem step486_1 : ∀ s : ColumnMask (h486 1),
    ∀ t : ColumnMask (h486 2), ColumnLegal s t →
      potential486 2 t ≤ potential486 1 s + maskCost t := by
  simp only [potential486,numPotential486,h486,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step486_1
private theorem step486_2 : ∀ s : ColumnMask (h486 2),
    ∀ t : ColumnMask (h486 3), ColumnLegal s t →
      potential486 3 t ≤ potential486 2 s + maskCost t := by
  simp only [potential486,numPotential486,h486,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step486_2
private theorem step486_3 : ∀ s : ColumnMask (h486 3),
    ∀ t : ColumnMask (h486 4), ColumnLegal s t →
      potential486 4 t ≤ potential486 3 s + maskCost t := by
  simp only [potential486,numPotential486,h486,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step486_3
private theorem step486_4 : ∀ s : ColumnMask (h486 4),
    ∀ t : ColumnMask (h486 5), ColumnLegal s t →
      potential486 5 t ≤ potential486 4 s + maskCost t := by
  simp only [potential486,numPotential486,h486,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step486_4
private theorem step486_5 : ∀ s : ColumnMask (h486 5),
    ∀ t : ColumnMask (h486 6), ColumnLegal s t →
      potential486 6 t ≤ potential486 5 s + maskCost t := by
  simp only [potential486,numPotential486,h486,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step486_5
private theorem step486_6 : ∀ s : ColumnMask (h486 6),
    ∀ t : ColumnMask (h486 7), ColumnLegal s t →
      potential486 7 t ≤ potential486 6 s + maskCost t := by
  simp only [potential486,numPotential486,h486,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step486_6
private theorem step486_7 : ∀ s : ColumnMask (h486 7),
    ∀ t : ColumnMask (h486 8), ColumnLegal s t →
      potential486 8 t ≤ potential486 7 s + maskCost t := by
  simp only [potential486,numPotential486,h486,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step486_7

private theorem steps486 : ∀ a : Fin 8, ∀ s : ColumnMask (h486 a.val),
    ∀ t : ColumnMask (h486 (a.val+1)), ColumnLegal s t →
      potential486 (a.val+1) t ≤ potential486 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step486_0
  · exact step486_1
  · exact step486_2
  · exact step486_3
  · exact step486_4
  · exact step486_5
  · exact step486_6
  · exact step486_7

private theorem terminal486 : ∀ s : ColumnMask (h486 8),
    11 ≤ potential486 8 s := by
  simp only [potential486,numPotential486,h486,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_486 : G1At 486 := by
  have hh : ∀ a : Fin 9, h486 a.val = colSize 486 a.val := by decide
  have hg : g 486 = 11 := by decide
  have cert : ColumnLowerCertificate 9 h486 11 :=
    { potential := potential486
      initial := initial486
      step := by
        intro a ha s t hl
        exact steps486 ⟨a,by omega⟩ s t hl
      terminal := terminal486 }
  apply certificate_g1 (height := h486) (w := 9) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_486
end Erdos168G1.BaseCases
