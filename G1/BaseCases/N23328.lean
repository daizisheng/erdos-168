import G1.BaseData.N23328
import G1.MaskCheck
import G1.TreeCertificate
namespace Erdos168G1.BaseCases
open BaseData
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private theorem initial23328 : ∀ s : ColumnMask (h23328 0),
    potential23328 0 s ≤ maskCost s := by
  simp only [potential23328,numPotential23328,h23328,PotentialTree.evalNum_eq,decode_encode]
  apply tree_initial_sound
  decide +kernel
#check initial23328
private theorem step23328_0 : ∀ s : ColumnMask (h23328 0),
    ∀ t : ColumnMask (h23328 1), ColumnLegal s t →
      potential23328 1 t ≤ potential23328 0 s + maskCost t := by
  simp only [potential23328,numPotential23328,h23328,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step23328_0
private theorem step23328_1 : ∀ s : ColumnMask (h23328 1),
    ∀ t : ColumnMask (h23328 2), ColumnLegal s t →
      potential23328 2 t ≤ potential23328 1 s + maskCost t := by
  simp only [potential23328,numPotential23328,h23328,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step23328_1
private theorem step23328_2 : ∀ s : ColumnMask (h23328 2),
    ∀ t : ColumnMask (h23328 3), ColumnLegal s t →
      potential23328 3 t ≤ potential23328 2 s + maskCost t := by
  simp only [potential23328,numPotential23328,h23328,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step23328_2
private theorem step23328_3 : ∀ s : ColumnMask (h23328 3),
    ∀ t : ColumnMask (h23328 4), ColumnLegal s t →
      potential23328 4 t ≤ potential23328 3 s + maskCost t := by
  simp only [potential23328,numPotential23328,h23328,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step23328_3
private theorem step23328_4 : ∀ s : ColumnMask (h23328 4),
    ∀ t : ColumnMask (h23328 5), ColumnLegal s t →
      potential23328 5 t ≤ potential23328 4 s + maskCost t := by
  simp only [potential23328,numPotential23328,h23328,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step23328_4
private theorem step23328_5 : ∀ s : ColumnMask (h23328 5),
    ∀ t : ColumnMask (h23328 6), ColumnLegal s t →
      potential23328 6 t ≤ potential23328 5 s + maskCost t := by
  simp only [potential23328,numPotential23328,h23328,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step23328_5
private theorem step23328_6 : ∀ s : ColumnMask (h23328 6),
    ∀ t : ColumnMask (h23328 7), ColumnLegal s t →
      potential23328 7 t ≤ potential23328 6 s + maskCost t := by
  simp only [potential23328,numPotential23328,h23328,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step23328_6
private theorem step23328_7 : ∀ s : ColumnMask (h23328 7),
    ∀ t : ColumnMask (h23328 8), ColumnLegal s t →
      potential23328 8 t ≤ potential23328 7 s + maskCost t := by
  simp only [potential23328,numPotential23328,h23328,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step23328_7
private theorem step23328_8 : ∀ s : ColumnMask (h23328 8),
    ∀ t : ColumnMask (h23328 9), ColumnLegal s t →
      potential23328 9 t ≤ potential23328 8 s + maskCost t := by
  simp only [potential23328,numPotential23328,h23328,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step23328_8
private theorem step23328_9 : ∀ s : ColumnMask (h23328 9),
    ∀ t : ColumnMask (h23328 10), ColumnLegal s t →
      potential23328 10 t ≤ potential23328 9 s + maskCost t := by
  simp only [potential23328,numPotential23328,h23328,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step23328_9
private theorem step23328_10 : ∀ s : ColumnMask (h23328 10),
    ∀ t : ColumnMask (h23328 11), ColumnLegal s t →
      potential23328 11 t ≤ potential23328 10 s + maskCost t := by
  simp only [potential23328,numPotential23328,h23328,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step23328_10
private theorem step23328_11 : ∀ s : ColumnMask (h23328 11),
    ∀ t : ColumnMask (h23328 12), ColumnLegal s t →
      potential23328 12 t ≤ potential23328 11 s + maskCost t := by
  simp only [potential23328,numPotential23328,h23328,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step23328_11
private theorem step23328_12 : ∀ s : ColumnMask (h23328 12),
    ∀ t : ColumnMask (h23328 13), ColumnLegal s t →
      potential23328 13 t ≤ potential23328 12 s + maskCost t := by
  simp only [potential23328,numPotential23328,h23328,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step23328_12
private theorem step23328_13 : ∀ s : ColumnMask (h23328 13),
    ∀ t : ColumnMask (h23328 14), ColumnLegal s t →
      potential23328 14 t ≤ potential23328 13 s + maskCost t := by
  simp only [potential23328,numPotential23328,h23328,PotentialTree.evalNum_eq,decode_encode]
  apply tree_step_sound
  · decide +kernel
  · decide +kernel
#check step23328_13

private theorem steps23328 : ∀ a : Fin 14, ∀ s : ColumnMask (h23328 a.val),
    ∀ t : ColumnMask (h23328 (a.val+1)), ColumnLegal s t →
      potential23328 (a.val+1) t ≤ potential23328 a.val s + maskCost t := by
  intro a
  fin_cases a
  · exact step23328_0
  · exact step23328_1
  · exact step23328_2
  · exact step23328_3
  · exact step23328_4
  · exact step23328_5
  · exact step23328_6
  · exact step23328_7
  · exact step23328_8
  · exact step23328_9
  · exact step23328_10
  · exact step23328_11
  · exact step23328_12
  · exact step23328_13

private theorem terminal23328 : ∀ s : ColumnMask (h23328 14),
    26 ≤ potential23328 14 s := by
  simp only [potential23328,numPotential23328,h23328,PotentialTree.evalNum_eq,decode_encode]
  apply tree_terminal_sound
  decide +kernel
theorem g1_23328 : G1At 23328 := by
  have hh : ∀ a : Fin 15, h23328 a.val = colSize 23328 a.val := by decide
  have hg : g 23328 = 26 := by decide
  have cert : ColumnLowerCertificate 15 h23328 26 :=
    { potential := potential23328
      initial := initial23328
      step := by
        intro a ha s t hl
        exact steps23328 ⟨a,by omega⟩ s t hl
      terminal := terminal23328 }
  apply certificate_g1 (height := h23328) (w := 15) (by decide) hh
  simpa only [hg] using cert
#print axioms g1_23328
end Erdos168G1.BaseCases
