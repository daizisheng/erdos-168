import G1.BaseData.N256
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial256 : ∀ s : ColumnMask (h256 0),
    potential256 0 s ≤ maskCost s := by
  simp only [potential256,numPotential256,h256,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial256
private theorem step256_0 : ∀ s : ColumnMask (h256 0),
    ∀ t : ColumnMask (h256 1), ColumnLegal s t →
      potential256 1 t ≤ potential256 0 s + maskCost t := by
  simp only [potential256,numPotential256,h256,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step256_0
private theorem step256_1 : ∀ s : ColumnMask (h256 1),
    ∀ t : ColumnMask (h256 2), ColumnLegal s t →
      potential256 2 t ≤ potential256 1 s + maskCost t := by
  simp only [potential256,numPotential256,h256,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step256_1
private theorem step256_2 : ∀ s : ColumnMask (h256 2),
    ∀ t : ColumnMask (h256 3), ColumnLegal s t →
      potential256 3 t ≤ potential256 2 s + maskCost t := by
  simp only [potential256,numPotential256,h256,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step256_2
private theorem step256_3 : ∀ s : ColumnMask (h256 3),
    ∀ t : ColumnMask (h256 4), ColumnLegal s t →
      potential256 4 t ≤ potential256 3 s + maskCost t := by
  simp only [potential256,numPotential256,h256,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step256_3
private theorem step256_4 : ∀ s : ColumnMask (h256 4),
    ∀ t : ColumnMask (h256 5), ColumnLegal s t →
      potential256 5 t ≤ potential256 4 s + maskCost t := by
  simp only [potential256,numPotential256,h256,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step256_4
private theorem step256_5 : ∀ s : ColumnMask (h256 5),
    ∀ t : ColumnMask (h256 6), ColumnLegal s t →
      potential256 6 t ≤ potential256 5 s + maskCost t := by
  simp only [potential256,numPotential256,h256,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step256_5
private theorem step256_6 : ∀ s : ColumnMask (h256 6),
    ∀ t : ColumnMask (h256 7), ColumnLegal s t →
      potential256 7 t ≤ potential256 6 s + maskCost t := by
  simp only [potential256,numPotential256,h256,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step256_6
private theorem step256_7 : ∀ s : ColumnMask (h256 7),
    ∀ t : ColumnMask (h256 8), ColumnLegal s t →
      potential256 8 t ≤ potential256 7 s + maskCost t := by
  simp only [potential256,numPotential256,h256,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step256_7

private theorem steps256 : ∀ a : Fin 8, ∀ s : ColumnMask (h256 a.val),
    ∀ t : ColumnMask (h256 (a.val+1)), ColumnLegal s t →
      potential256 (a.val+1) t ≤ potential256 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step256_0
  · exact step256_1
  · exact step256_2
  · exact step256_3
  · exact step256_4
  · exact step256_5
  · exact step256_6
  · exact step256_7

private theorem terminal256 : ∀ s : ColumnMask (h256 8),
    9 ≤ potential256 8 s := by
  simp only [potential256,numPotential256,h256,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_256 : G1At 256 := by
  have hh : ∀ a : Fin 9, h256 a.val = colSize 256 a.val := by decide
  have hg : g 256 = 9 := by decide
  have cert : ColumnLowerCertificate 9 h256 9 :=
    { potential := potential256
      initial := initial256
      step := by
        intro a ha s t hl
        exact steps256 ⟨a,by omega⟩ s t hl
      terminal := terminal256 }
  apply certificate_g1 (height := h256) (w := 9) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_256
end Erdos168G1.BaseCases
