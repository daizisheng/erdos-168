import G1.BaseData.N768
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial768 : ∀ s : ColumnMask (h768 0),
    potential768 0 s ≤ maskCost s := by
  simp only [potential768,numPotential768,h768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial768
private theorem step768_0 : ∀ s : ColumnMask (h768 0),
    ∀ t : ColumnMask (h768 1), ColumnLegal s t →
      potential768 1 t ≤ potential768 0 s + maskCost t := by
  simp only [potential768,numPotential768,h768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step768_0
private theorem step768_1 : ∀ s : ColumnMask (h768 1),
    ∀ t : ColumnMask (h768 2), ColumnLegal s t →
      potential768 2 t ≤ potential768 1 s + maskCost t := by
  simp only [potential768,numPotential768,h768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step768_1
private theorem step768_2 : ∀ s : ColumnMask (h768 2),
    ∀ t : ColumnMask (h768 3), ColumnLegal s t →
      potential768 3 t ≤ potential768 2 s + maskCost t := by
  simp only [potential768,numPotential768,h768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step768_2
private theorem step768_3 : ∀ s : ColumnMask (h768 3),
    ∀ t : ColumnMask (h768 4), ColumnLegal s t →
      potential768 4 t ≤ potential768 3 s + maskCost t := by
  simp only [potential768,numPotential768,h768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step768_3
private theorem step768_4 : ∀ s : ColumnMask (h768 4),
    ∀ t : ColumnMask (h768 5), ColumnLegal s t →
      potential768 5 t ≤ potential768 4 s + maskCost t := by
  simp only [potential768,numPotential768,h768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step768_4
private theorem step768_5 : ∀ s : ColumnMask (h768 5),
    ∀ t : ColumnMask (h768 6), ColumnLegal s t →
      potential768 6 t ≤ potential768 5 s + maskCost t := by
  simp only [potential768,numPotential768,h768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step768_5
private theorem step768_6 : ∀ s : ColumnMask (h768 6),
    ∀ t : ColumnMask (h768 7), ColumnLegal s t →
      potential768 7 t ≤ potential768 6 s + maskCost t := by
  simp only [potential768,numPotential768,h768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step768_6
private theorem step768_7 : ∀ s : ColumnMask (h768 7),
    ∀ t : ColumnMask (h768 8), ColumnLegal s t →
      potential768 8 t ≤ potential768 7 s + maskCost t := by
  simp only [potential768,numPotential768,h768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step768_7
private theorem step768_8 : ∀ s : ColumnMask (h768 8),
    ∀ t : ColumnMask (h768 9), ColumnLegal s t →
      potential768 9 t ≤ potential768 8 s + maskCost t := by
  simp only [potential768,numPotential768,h768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step768_8

private theorem steps768 : ∀ a : Fin 9, ∀ s : ColumnMask (h768 a.val),
    ∀ t : ColumnMask (h768 (a.val+1)), ColumnLegal s t →
      potential768 (a.val+1) t ≤ potential768 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step768_0
  · exact step768_1
  · exact step768_2
  · exact step768_3
  · exact step768_4
  · exact step768_5
  · exact step768_6
  · exact step768_7
  · exact step768_8

private theorem terminal768 : ∀ s : ColumnMask (h768 9),
    12 ≤ potential768 9 s := by
  simp only [potential768,numPotential768,h768,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_768 : G1At 768 := by
  have hh : ∀ a : Fin 10, h768 a.val = colSize 768 a.val := by decide
  have hg : g 768 = 12 := by decide
  have cert : ColumnLowerCertificate 10 h768 12 :=
    { potential := potential768
      initial := initial768
      step := by
        intro a ha s t hl
        exact steps768 ⟨a,by omega⟩ s t hl
      terminal := terminal768 }
  apply certificate_g1 (height := h768) (w := 10) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_768
end Erdos168G1.BaseCases
