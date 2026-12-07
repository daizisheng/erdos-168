import G1.HorizontalGrammar
import G1.HorizontalCrossings
import G1.VerticalLanguage

namespace Erdos168G1
open Strip Words

theorem blockPower_M (q j : ℕ) (hj : j<q) :
    (blockPower q)[3*j+2]?=some .M := by
  induction q generalizing j with
  | zero => omega
  | succ q ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hh := ih j (by omega)
      have he : 3*(j+1)+2=(3*j+2)+1+1+1 := by omega
      simpa only [Nat.succ_eq_add_one,blockPower,he,List.getElem?_cons_succ] using hh

theorem blockPower_M_mod (q i : ℕ) (hi : i<3*q) (hm : i%3=2) :
    (blockPower q)[i]?=some .M := by
  have he : i=3*(i/3)+2 := by omega
  have hh := blockPower_M q (i/3) (by omega)
  simpa only [←he] using hh

theorem periodic_M_forced {n len q : ℕ} {D Y : Finset Point} {kind : CapKind}
    (hY : IsCover D Y) (hD : ∀ a, (a,3)∈board n → (a,3)∈D) (hlen : 2≤len)
    (hs : HasStripShape (transpose D) len kind)
    (he : (Y.filter (fun p => p.2<3)).card=len+capOffset kind)
    (hv : Valid (horizontalWord Y len)) (hl3 : rowLength n 3+2=len)
    (tail : List Words.Letter) (hw : horizontalWord Y len=blockPower q++tail)
    (hwidth : rowLength n 3≤3*q+1) :
    ∀ a, (a,3)∈board n → a%3=1 → (a,3)∈Y := by
  intro a ha hcol
  have ha' := (board_rows n a 3).mp ha
  have hi : a+1<3*q := by omega
  have hm : (horizontalWord Y len)[a+1]?=some .M := by
    rw [hw,List.getElem?_append_left (by rw [Words.blockPower_length]; exact hi)]
    exact blockPower_M_mod q (a+1) hi (by omega)
  have hh := horizontal_internal_M_forced hY (by omega) hs he hv (a+1)
    (by omega) (by omega) hm (by simpa only [Nat.add_sub_cancel] using hD a ha)
  simpa only [Nat.add_sub_cancel] using hh

theorem initial_M_periodic_forced {n len q : ℕ} {D Y : Finset Point} {kind : CapKind}
    (hY : IsCover D Y) (hD : ∀ a, (a,3)∈board n → (a,3)∈D) (hlen : 2≤len)
    (hs : HasStripShape (transpose D) len kind)
    (he : (Y.filter (fun p => p.2<3)).card=len+capOffset kind)
    (hv : Valid (horizontalWord Y len)) (hl3 : rowLength n 3+2=len)
    (tail : List Words.Letter) (hw : horizontalWord Y len=.M::(blockPower q++tail))
    (hwidth : rowLength n 3≤3*q+2) :
    ∀ a, (a,3)∈board n → a%3=2 → (a,3)∈Y := by
  intro a ha hcol
  have ha' := (board_rows n a 3).mp ha
  have hi : a<3*q := by omega
  have hm : (horizontalWord Y len)[a+1]?=some .M := by
    rw [hw,List.getElem?_cons_succ,List.getElem?_append_left (by rw [Words.blockPower_length]; exact hi)]
    exact blockPower_M_mod q a hi hcol
  have hh := horizontal_internal_M_forced hY (by omega) hs he hv (a+1)
    (by omega) (by omega) hm (by simpa only [Nat.add_sub_cancel] using hD a ha)
  simpa only [Nat.add_sub_cancel] using hh

theorem row3_colour_to_restriction {n c : ℕ} {Y : Finset Point}
    (hrow : ∀ a, (a,3)∈board n → a%3=c → (a,3)∈Y) :
    ∀ p∈board (n/27), p.2=0 → colour p=c → p∈restrictedCover n Y 0 3 := by
  intro p hp hy hc
  obtain ⟨a,b⟩ := p
  dsimp only at hy
  subst b
  have ha : (a,3)∈board n := by
    have hh := (shift_mem_board n 0 3 (a,0)).mpr (by simpa using hp)
    simpa only [shift,Nat.add_zero,Nat.zero_add] using hh
  have hcol : a%3=c := by simpa only [colour,Nat.mul_zero,Nat.add_zero] using hc
  apply Finset.mem_filter.mpr
  exact ⟨by simpa using hp,by simpa only [shift,Nat.add_zero,Nat.zero_add] using hrow a ha hcol⟩

#print axioms periodic_M_forced
#print axioms initial_M_periodic_forced
end Erdos168G1
