import G1.NumericMasks

namespace Erdos168G1

def MaskLE {h : ℕ} (s t : ColumnMask h) : Prop := ∀ i, s i=true → t i=true

def requiredMask {h k : ℕ} (s : ColumnMask h) : ColumnMask k := fun b =>
  if hb : b.val+1<h then !(s ⟨b.val,by omega⟩ || s ⟨b.val+1,hb⟩) else false

theorem required_le_of_legal {h k : ℕ} {s : ColumnMask h} {t : ColumnMask k}
    (hl : ColumnLegal s t) : MaskLE (requiredMask s) t := by
  intro b hb
  unfold requiredMask at hb
  split_ifs at hb with hh
  · have hv := hl b hh
    cases h0 : s ⟨b.val,by omega⟩ <;> cases h1 : s ⟨b.val+1,hh⟩ <;>
      simp_all

end Erdos168G1
