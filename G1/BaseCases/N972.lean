import G1.BaseData.N972
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial972 : ∀ s : ColumnMask (h972 0),
    potential972 0 s ≤ maskCost s := by
  simp only [potential972,numPotential972,h972,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial972
private theorem step972_0 : ∀ s : ColumnMask (h972 0),
    ∀ t : ColumnMask (h972 1), ColumnLegal s t →
      potential972 1 t ≤ potential972 0 s + maskCost t := by
  simp only [potential972,numPotential972,h972,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step972_0
private theorem step972_1 : ∀ s : ColumnMask (h972 1),
    ∀ t : ColumnMask (h972 2), ColumnLegal s t →
      potential972 2 t ≤ potential972 1 s + maskCost t := by
  simp only [potential972,numPotential972,h972,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step972_1
private theorem step972_2 : ∀ s : ColumnMask (h972 2),
    ∀ t : ColumnMask (h972 3), ColumnLegal s t →
      potential972 3 t ≤ potential972 2 s + maskCost t := by
  simp only [potential972,numPotential972,h972,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step972_2
private theorem step972_3 : ∀ s : ColumnMask (h972 3),
    ∀ t : ColumnMask (h972 4), ColumnLegal s t →
      potential972 4 t ≤ potential972 3 s + maskCost t := by
  simp only [potential972,numPotential972,h972,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step972_3
private theorem step972_4 : ∀ s : ColumnMask (h972 4),
    ∀ t : ColumnMask (h972 5), ColumnLegal s t →
      potential972 5 t ≤ potential972 4 s + maskCost t := by
  simp only [potential972,numPotential972,h972,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step972_4
private theorem step972_5 : ∀ s : ColumnMask (h972 5),
    ∀ t : ColumnMask (h972 6), ColumnLegal s t →
      potential972 6 t ≤ potential972 5 s + maskCost t := by
  simp only [potential972,numPotential972,h972,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step972_5
private theorem step972_6 : ∀ s : ColumnMask (h972 6),
    ∀ t : ColumnMask (h972 7), ColumnLegal s t →
      potential972 7 t ≤ potential972 6 s + maskCost t := by
  simp only [potential972,numPotential972,h972,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step972_6
private theorem step972_7 : ∀ s : ColumnMask (h972 7),
    ∀ t : ColumnMask (h972 8), ColumnLegal s t →
      potential972 8 t ≤ potential972 7 s + maskCost t := by
  simp only [potential972,numPotential972,h972,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step972_7
private theorem step972_8 : ∀ s : ColumnMask (h972 8),
    ∀ t : ColumnMask (h972 9), ColumnLegal s t →
      potential972 9 t ≤ potential972 8 s + maskCost t := by
  simp only [potential972,numPotential972,h972,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step972_8

private theorem steps972 : ∀ a : Fin 9, ∀ s : ColumnMask (h972 a.val),
    ∀ t : ColumnMask (h972 (a.val+1)), ColumnLegal s t →
      potential972 (a.val+1) t ≤ potential972 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step972_0
  · exact step972_1
  · exact step972_2
  · exact step972_3
  · exact step972_4
  · exact step972_5
  · exact step972_6
  · exact step972_7
  · exact step972_8

private theorem terminal972 : ∀ s : ColumnMask (h972 9),
    13 ≤ potential972 9 s := by
  simp only [potential972,numPotential972,h972,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_972 : G1At 972 := by
  have hh : ∀ a : Fin 10, h972 a.val = colSize 972 a.val := by decide
  have hg : g 972 = 13 := by decide
  have cert : ColumnLowerCertificate 10 h972 13 :=
    { potential := potential972
      initial := initial972
      step := by
        intro a ha s t hl
        exact steps972 ⟨a,by omega⟩ s t hl
      terminal := terminal972 }
  apply certificate_g1 (height := h972) (w := 10) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_972
end Erdos168G1.BaseCases
