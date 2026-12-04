import G1.BaseData.N864
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial864 : ∀ s : ColumnMask (h864 0),
    potential864 0 s ≤ maskCost s := by
  simp only [potential864,numPotential864,h864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial864
private theorem step864_0 : ∀ s : ColumnMask (h864 0),
    ∀ t : ColumnMask (h864 1), ColumnLegal s t →
      potential864 1 t ≤ potential864 0 s + maskCost t := by
  simp only [potential864,numPotential864,h864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step864_0
private theorem step864_1 : ∀ s : ColumnMask (h864 1),
    ∀ t : ColumnMask (h864 2), ColumnLegal s t →
      potential864 2 t ≤ potential864 1 s + maskCost t := by
  simp only [potential864,numPotential864,h864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step864_1
private theorem step864_2 : ∀ s : ColumnMask (h864 2),
    ∀ t : ColumnMask (h864 3), ColumnLegal s t →
      potential864 3 t ≤ potential864 2 s + maskCost t := by
  simp only [potential864,numPotential864,h864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step864_2
private theorem step864_3 : ∀ s : ColumnMask (h864 3),
    ∀ t : ColumnMask (h864 4), ColumnLegal s t →
      potential864 4 t ≤ potential864 3 s + maskCost t := by
  simp only [potential864,numPotential864,h864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step864_3
private theorem step864_4 : ∀ s : ColumnMask (h864 4),
    ∀ t : ColumnMask (h864 5), ColumnLegal s t →
      potential864 5 t ≤ potential864 4 s + maskCost t := by
  simp only [potential864,numPotential864,h864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step864_4
private theorem step864_5 : ∀ s : ColumnMask (h864 5),
    ∀ t : ColumnMask (h864 6), ColumnLegal s t →
      potential864 6 t ≤ potential864 5 s + maskCost t := by
  simp only [potential864,numPotential864,h864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step864_5
private theorem step864_6 : ∀ s : ColumnMask (h864 6),
    ∀ t : ColumnMask (h864 7), ColumnLegal s t →
      potential864 7 t ≤ potential864 6 s + maskCost t := by
  simp only [potential864,numPotential864,h864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step864_6
private theorem step864_7 : ∀ s : ColumnMask (h864 7),
    ∀ t : ColumnMask (h864 8), ColumnLegal s t →
      potential864 8 t ≤ potential864 7 s + maskCost t := by
  simp only [potential864,numPotential864,h864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step864_7
private theorem step864_8 : ∀ s : ColumnMask (h864 8),
    ∀ t : ColumnMask (h864 9), ColumnLegal s t →
      potential864 9 t ≤ potential864 8 s + maskCost t := by
  simp only [potential864,numPotential864,h864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step864_8

private theorem steps864 : ∀ a : Fin 9, ∀ s : ColumnMask (h864 a.val),
    ∀ t : ColumnMask (h864 (a.val+1)), ColumnLegal s t →
      potential864 (a.val+1) t ≤ potential864 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step864_0
  · exact step864_1
  · exact step864_2
  · exact step864_3
  · exact step864_4
  · exact step864_5
  · exact step864_6
  · exact step864_7
  · exact step864_8

private theorem terminal864 : ∀ s : ColumnMask (h864 9),
    13 ≤ potential864 9 s := by
  simp only [potential864,numPotential864,h864,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_864 : G1At 864 := by
  have hh : ∀ a : Fin 10, h864 a.val = colSize 864 a.val := by decide
  have hg : g 864 = 13 := by decide
  have cert : ColumnLowerCertificate 10 h864 13 :=
    { potential := potential864
      initial := initial864
      step := by
        intro a ha s t hl
        exact steps864 ⟨a,by omega⟩ s t hl
      terminal := terminal864 }
  apply certificate_g1 (height := h864) (w := 10) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_864
end Erdos168G1.BaseCases
