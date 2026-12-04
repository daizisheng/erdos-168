import G1.HorizontalWord
import G1.WordPositions

namespace Erdos168G1
open Strip Words

theorem readRows_get (Y : Finset Point) (b n i : ℕ) (hi : i<n) :
    (readRows Y b n)[i]?=some (readMask Y (b+i)) := by
  induction n generalizing b i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readRows]
    | succ i =>
      have hh := ih (b+1) i (by omega)
      simpa only [readRows,List.getElem?_cons_succ,Nat.succ_eq_add_one,
        Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

theorem horizontalWord_get (Y : Finset Point) (n i : ℕ) (hi : i<n) :
    (horizontalWord Y n)[i]?=some (asLetter (readMask (transpose Y) i)) := by
  unfold horizontalWord
  rw [List.getElem?_map,readRows_get _ 0 n i hi]
  simp only [Nat.zero_add,Option.map_some]

theorem horizontalWord_length (Y : Finset Point) (n : ℕ) :
    (horizontalWord Y n).length=n := by
  simp only [horizontalWord,List.length_map,readRows_length]

theorem horizontal_internal_M_forced {D Y : Finset Point} (hY : IsCover D Y)
    {n : ℕ} {kind : CapKind} (hn : 0<n)
    (hs : HasStripShape (transpose D) n kind)
    (he : (Y.filter (fun p => p.2<3)).card=n+capOffset kind)
    (hv : Valid (horizontalWord Y n))
    (i : ℕ) (hi0 : 0<i) (hi1 : i+1<n)
    (hm : (horizontalWord Y n)[i]?=some .M)
    (hout : (i-1,3)∈D) : (i-1,3)∈Y := by
  have ht := transpose_cover hY
  have hc : ((transpose Y).filter (fun p => p.1<3)).card=n+capOffset kind := by
    rw [transpose_column_card,he]
  have s0 := strip_small_at ht hn hs hc (i-1) (by omega)
  have s1 := strip_small_at ht hn hs hc i (by omega)
  have hlen := horizontalWord_length Y n
  obtain ⟨a,b,ha,hb,hab⟩ := valid_at hv (i-1) (by omega)
  rw [horizontalWord_get Y n (i-1) (by omega)] at ha
  have hi : i-1+1=i := by omega
  rw [hi,hm] at hb
  have hea : a=asLetter (readMask (transpose Y) (i-1)) := (Option.some.inj ha).symm
  have heb : b=.M := (Option.some.inj hb).symm
  subst a; subst b
  have hnot : asLetter (readMask (transpose Y) (i-1))≠.R := by
    intro hh
    simp [Words.Step,hh] at hab
  have hM : asLetter (readMask (transpose Y) i)=.M := by
    rw [horizontalWord_get Y n i (by omega)] at hm
    exact Option.some.inj hm
  have ho := outside_forced ht (i-1)
    (shape_full hs 2 _ (by decide) (by omega))
    (shape_full hs 2 _ (by decide) (by omega))
    ((mem_transpose D 3 (i-1)).mpr hout) s0
    (by simpa only [hi] using s1) hnot
    (by rw [hi,hM]; decide)
  exact (mem_transpose Y 3 (i-1)).mp ho

theorem horizontal_crossing_count {D Y : Finset Point} (hY : IsCover D Y)
    {n : ℕ} {kind : CapKind} (hn : 2≤n)
    (hs : HasStripShape (transpose D) n kind)
    (he : (Y.filter (fun p => p.2<3)).card=n+capOffset kind)
    (hv : Valid (horizontalWord Y n))
    (hrow : ∀ a, a+2<n → (a,3)∈D) :
    count .M (horizontalWord Y n)≤selectedRow Y 3+
      first .M (horizontalWord Y n)+last .M (horizontalWord Y n) := by
  have hlen := horizontalWord_length Y n
  have hc := internal_positions_card .M (horizontalWord Y n) (by omega)
  have hinj : (internalPositions .M (horizontalWord Y n)).card≤selectedRow Y 3 := by
    apply Finset.card_le_card_of_injOn (fun i => (i-1,3))
    · intro i hi
      obtain ⟨hp,h0,h1⟩ := Finset.mem_filter.mp hi
      obtain ⟨_,hm⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      refine ⟨?_,rfl⟩
      exact horizontal_internal_M_forced hY (by omega) hs he hv i h0 (by omega) hm
        (hrow (i-1) (by omega))
    · intro i hi j hj hij
      have hi0 := (Finset.mem_filter.mp hi).2.1
      have hj0 := (Finset.mem_filter.mp hj).2.1
      have hh := congrArg Prod.fst hij
      dsimp only at hh
      omega
  omega

#print axioms horizontal_internal_M_forced
#print axioms horizontal_crossing_count
end Erdos168G1
