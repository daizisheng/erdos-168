import G1.BaseData.N512
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial512 : ∀ s : ColumnMask (h512 0),
    potential512 0 s ≤ maskCost s := by
  simp only [potential512,numPotential512,h512,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial512
private theorem step512_0 : ∀ s : ColumnMask (h512 0),
    ∀ t : ColumnMask (h512 1), ColumnLegal s t →
      potential512 1 t ≤ potential512 0 s + maskCost t := by
  simp only [potential512,numPotential512,h512,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step512_0
private theorem step512_1 : ∀ s : ColumnMask (h512 1),
    ∀ t : ColumnMask (h512 2), ColumnLegal s t →
      potential512 2 t ≤ potential512 1 s + maskCost t := by
  simp only [potential512,numPotential512,h512,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step512_1
private theorem step512_2 : ∀ s : ColumnMask (h512 2),
    ∀ t : ColumnMask (h512 3), ColumnLegal s t →
      potential512 3 t ≤ potential512 2 s + maskCost t := by
  simp only [potential512,numPotential512,h512,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step512_2
private theorem step512_3 : ∀ s : ColumnMask (h512 3),
    ∀ t : ColumnMask (h512 4), ColumnLegal s t →
      potential512 4 t ≤ potential512 3 s + maskCost t := by
  simp only [potential512,numPotential512,h512,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step512_3
private theorem step512_4 : ∀ s : ColumnMask (h512 4),
    ∀ t : ColumnMask (h512 5), ColumnLegal s t →
      potential512 5 t ≤ potential512 4 s + maskCost t := by
  simp only [potential512,numPotential512,h512,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step512_4
private theorem step512_5 : ∀ s : ColumnMask (h512 5),
    ∀ t : ColumnMask (h512 6), ColumnLegal s t →
      potential512 6 t ≤ potential512 5 s + maskCost t := by
  simp only [potential512,numPotential512,h512,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step512_5
private theorem step512_6 : ∀ s : ColumnMask (h512 6),
    ∀ t : ColumnMask (h512 7), ColumnLegal s t →
      potential512 7 t ≤ potential512 6 s + maskCost t := by
  simp only [potential512,numPotential512,h512,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step512_6
private theorem step512_7 : ∀ s : ColumnMask (h512 7),
    ∀ t : ColumnMask (h512 8), ColumnLegal s t →
      potential512 8 t ≤ potential512 7 s + maskCost t := by
  simp only [potential512,numPotential512,h512,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step512_7
private theorem step512_8 : ∀ s : ColumnMask (h512 8),
    ∀ t : ColumnMask (h512 9), ColumnLegal s t →
      potential512 9 t ≤ potential512 8 s + maskCost t := by
  simp only [potential512,numPotential512,h512,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step512_8

private theorem steps512 : ∀ a : Fin 9, ∀ s : ColumnMask (h512 a.val),
    ∀ t : ColumnMask (h512 (a.val+1)), ColumnLegal s t →
      potential512 (a.val+1) t ≤ potential512 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step512_0
  · exact step512_1
  · exact step512_2
  · exact step512_3
  · exact step512_4
  · exact step512_5
  · exact step512_6
  · exact step512_7
  · exact step512_8

private theorem terminal512 : ∀ s : ColumnMask (h512 9),
    11 ≤ potential512 9 s := by
  simp only [potential512,numPotential512,h512,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_512 : G1At 512 := by
  have hh : ∀ a : Fin 10, h512 a.val = colSize 512 a.val := by decide
  have hg : g 512 = 11 := by decide
  have cert : ColumnLowerCertificate 10 h512 11 :=
    { potential := potential512
      initial := initial512
      step := by
        intro a ha s t hl
        exact steps512 ⟨a,by omega⟩ s t hl
      terminal := terminal512 }
  apply certificate_g1 (height := h512) (w := 10) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_512
end Erdos168G1.BaseCases
