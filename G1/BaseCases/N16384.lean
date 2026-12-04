import G1.BaseData.N16384
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial16384 : ∀ s : ColumnMask (h16384 0),
    potential16384 0 s ≤ maskCost s := by
  simp only [potential16384,numPotential16384,h16384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial16384
private theorem step16384_0 : ∀ s : ColumnMask (h16384 0),
    ∀ t : ColumnMask (h16384 1), ColumnLegal s t →
      potential16384 1 t ≤ potential16384 0 s + maskCost t := by
  simp only [potential16384,numPotential16384,h16384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step16384_0
private theorem step16384_1 : ∀ s : ColumnMask (h16384 1),
    ∀ t : ColumnMask (h16384 2), ColumnLegal s t →
      potential16384 2 t ≤ potential16384 1 s + maskCost t := by
  simp only [potential16384,numPotential16384,h16384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step16384_1
private theorem step16384_2 : ∀ s : ColumnMask (h16384 2),
    ∀ t : ColumnMask (h16384 3), ColumnLegal s t →
      potential16384 3 t ≤ potential16384 2 s + maskCost t := by
  simp only [potential16384,numPotential16384,h16384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step16384_2
private theorem step16384_3 : ∀ s : ColumnMask (h16384 3),
    ∀ t : ColumnMask (h16384 4), ColumnLegal s t →
      potential16384 4 t ≤ potential16384 3 s + maskCost t := by
  simp only [potential16384,numPotential16384,h16384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step16384_3
private theorem step16384_4 : ∀ s : ColumnMask (h16384 4),
    ∀ t : ColumnMask (h16384 5), ColumnLegal s t →
      potential16384 5 t ≤ potential16384 4 s + maskCost t := by
  simp only [potential16384,numPotential16384,h16384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step16384_4
private theorem step16384_5 : ∀ s : ColumnMask (h16384 5),
    ∀ t : ColumnMask (h16384 6), ColumnLegal s t →
      potential16384 6 t ≤ potential16384 5 s + maskCost t := by
  simp only [potential16384,numPotential16384,h16384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step16384_5
private theorem step16384_6 : ∀ s : ColumnMask (h16384 6),
    ∀ t : ColumnMask (h16384 7), ColumnLegal s t →
      potential16384 7 t ≤ potential16384 6 s + maskCost t := by
  simp only [potential16384,numPotential16384,h16384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step16384_6
private theorem step16384_7 : ∀ s : ColumnMask (h16384 7),
    ∀ t : ColumnMask (h16384 8), ColumnLegal s t →
      potential16384 8 t ≤ potential16384 7 s + maskCost t := by
  simp only [potential16384,numPotential16384,h16384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step16384_7
private theorem step16384_8 : ∀ s : ColumnMask (h16384 8),
    ∀ t : ColumnMask (h16384 9), ColumnLegal s t →
      potential16384 9 t ≤ potential16384 8 s + maskCost t := by
  simp only [potential16384,numPotential16384,h16384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step16384_8
private theorem step16384_9 : ∀ s : ColumnMask (h16384 9),
    ∀ t : ColumnMask (h16384 10), ColumnLegal s t →
      potential16384 10 t ≤ potential16384 9 s + maskCost t := by
  simp only [potential16384,numPotential16384,h16384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step16384_9
private theorem step16384_10 : ∀ s : ColumnMask (h16384 10),
    ∀ t : ColumnMask (h16384 11), ColumnLegal s t →
      potential16384 11 t ≤ potential16384 10 s + maskCost t := by
  simp only [potential16384,numPotential16384,h16384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step16384_10
private theorem step16384_11 : ∀ s : ColumnMask (h16384 11),
    ∀ t : ColumnMask (h16384 12), ColumnLegal s t →
      potential16384 12 t ≤ potential16384 11 s + maskCost t := by
  simp only [potential16384,numPotential16384,h16384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step16384_11
private theorem step16384_12 : ∀ s : ColumnMask (h16384 12),
    ∀ t : ColumnMask (h16384 13), ColumnLegal s t →
      potential16384 13 t ≤ potential16384 12 s + maskCost t := by
  simp only [potential16384,numPotential16384,h16384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step16384_12
private theorem step16384_13 : ∀ s : ColumnMask (h16384 13),
    ∀ t : ColumnMask (h16384 14), ColumnLegal s t →
      potential16384 14 t ≤ potential16384 13 s + maskCost t := by
  simp only [potential16384,numPotential16384,h16384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step16384_13

private theorem steps16384 : ∀ a : Fin 14, ∀ s : ColumnMask (h16384 a.val),
    ∀ t : ColumnMask (h16384 (a.val+1)), ColumnLegal s t →
      potential16384 (a.val+1) t ≤ potential16384 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step16384_0
  · exact step16384_1
  · exact step16384_2
  · exact step16384_3
  · exact step16384_4
  · exact step16384_5
  · exact step16384_6
  · exact step16384_7
  · exact step16384_8
  · exact step16384_9
  · exact step16384_10
  · exact step16384_11
  · exact step16384_12
  · exact step16384_13

private theorem terminal16384 : ∀ s : ColumnMask (h16384 14),
    24 ≤ potential16384 14 s := by
  simp only [potential16384,numPotential16384,h16384,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_16384 : G1At 16384 := by
  have hh : ∀ a : Fin 15, h16384 a.val = colSize 16384 a.val := by decide
  have hg : g 16384 = 24 := by decide
  have cert : ColumnLowerCertificate 15 h16384 24 :=
    { potential := potential16384
      initial := initial16384
      step := by
        intro a ha s t hl
        exact steps16384 ⟨a,by omega⟩ s t hl
      terminal := terminal16384 }
  apply certificate_g1 (height := h16384) (w := 15) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_16384
end Erdos168G1.BaseCases
