import G1.StripBoundary
import G1.ColumnBudgets
import G1.VerticalWord

namespace Erdos168G1
open Strip Words

def selectedRow (Y : Finset Point) (b : ℕ) : ℕ := (Y.filter (fun p => p.2=b)).card

theorem transpose_selected_column (Y : Finset Point) (a : ℕ) :
    selectedColumn (transpose Y) a=selectedRow Y a := by
  apply Finset.card_bij (fun p _ => p.swap)
  · intro p hp
    obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(mem_transpose Y p.1 p.2).mp hp,hx⟩
  · intro p hp q hq he
    have hh := congrArg Prod.swap he
    simpa only [Prod.swap_swap] using hh
  · intro p hp
    obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hp
    exact ⟨p.swap,Finset.mem_filter.mpr ⟨(mem_transpose Y p.2 p.1).mpr hp,hx⟩,by simp⟩

def horizontalWord (Y : Finset Point) (n : ℕ) : List Letter :=
  (readRows (transpose Y) 0 n).map asLetter

theorem normalized_horizontal {D Y : Finset Point} (hY : IsCover D Y)
    (m : ℕ) (kind : CapKind) (hk : kind=.H212 ∨ kind=.H122 ∨ kind=.H221)
    (hshape : HasStripShape (transpose D) (m+1) kind)
    (heq : (Y.filter (fun p => p.2<3)).card=m+2) :
    ∃ u v : ℕ, u+v=1 ∧
      Valid (horizontalWord Y (m+1)) ∧ (horizontalWord Y (m+1)).length=m+1 ∧
      count .L (horizontalWord Y (m+1))+u=selectedRow Y 0 ∧
      count .M (horizontalWord Y (m+1))+v=selectedRow Y 1 ∧
      count .R (horizontalWord Y (m+1))=selectedRow Y 2 ∧
      last .R (horizontalWord Y (m+1))≤u ∧ last .L (horizontalWord Y (m+1))≤v ∧
      ((kind=.H122 ∨ kind=.H221) → u=1 ∧ v=0 ∧ last .L (horizontalWord Y (m+1))=0 ∧
        last .R (horizontalWord Y (m+1))=0) := by
  have ht := transpose_cover hY
  have hoff : capOffset kind=1 := by rcases hk with rfl | rfl | rfl <;> rfl
  have hcost : ((transpose Y).filter (fun p => p.1<3)).card=m+1+capOffset kind := by
    rw [transpose_column_card,heq,hoff]
  obtain ⟨hf,hz,hc⟩ := actual_capped_strip_equality ht m kind hshape hcost
  have hsmall := small_last _ _ (initial_zero_small _ hf) hz
  simp only [last_readRows,Nat.zero_add] at hsmall
  have hcap := cap_legal_read ht (m+1) (by omega) kind (shape_cap hshape)
    (fun i hi => shape_full hshape i m hi (by omega))
  simp only [Nat.add_sub_cancel] at hcap
  let cap := repairCap (readMask (transpose Y) m) (readCap (transpose Y) (m+1))
  have hrepair : capCost cap=1 := by
    exact (repair_cap_cost kind _ _ hsmall hcap hc).trans hoff
  have huv : capFirst cap+capSecond cap=1 := by
    unfold capFirst capSecond capCost at *
    omega
  have hcol (i : Fin 3) := normalized_actual_columns ht m kind hshape hcost i
  have hL := hcol ⟨0,by decide⟩
  have hM := hcol ⟨1,by decide⟩
  have hR := hcol ⟨2,by decide⟩
  change (count (colLetter 0) (horizontalWord Y (m+1)) : ℤ)+capColumn cap 0=selectedColumn (transpose Y) 0 at hL
  change (count (colLetter 1) (horizontalWord Y (m+1)) : ℤ)+capColumn cap 1=selectedColumn (transpose Y) 1 at hM
  change (count (colLetter 2) (horizontalWord Y (m+1)) : ℤ)+capColumn cap 2=selectedColumn (transpose Y) 2 at hR
  rw [transpose_selected_column] at hL hM hR
  norm_num [colLetter,capColumn] at hL hM hR
  refine ⟨capFirst cap,capSecond cap,huv,?_,?_,by omega,by omega,by omega,?_,?_,?_⟩
  · simpa only [horizontalWord,readRows,Nat.zero_add] using normalized_valid _ _ (initial_zero_small _ hf) hz
  · simp only [horizontalWord,List.length_map,readRows_length]
  · have hb : ∀ kind a c, (kind=.H212 ∨ kind=.H122 ∨ kind=.H221) →
        Small a → CapLegal kind a c → capCost c=1+phi a →
        (if Words.Letter.R=asLetter a then 1 else 0)≤capFirst (repairCap a c) := by decide +kernel
    have hh := hb kind _ _ hk hsmall hcap (by omega)
    simpa only [horizontalWord,readRows,Nat.zero_add,last_asLetter,last_readRows] using hh
  · have hb : ∀ kind a c, (kind=.H212 ∨ kind=.H122 ∨ kind=.H221) →
        Small a → CapLegal kind a c → capCost c=1+phi a →
        (if Words.Letter.L=asLetter a then 1 else 0)≤capSecond (repairCap a c) := by decide +kernel
    have hh := hb kind _ _ hk hsmall hcap (by omega)
    simpa only [horizontalWord,readRows,Nat.zero_add,last_asLetter,last_readRows] using hh
  · intro hkind
    have hb : ∀ kind a c, (kind=.H122 ∨ kind=.H221) → Small a → CapLegal kind a c →
        capCost c=1+phi a → capFirst (repairCap a c)=1 ∧ capSecond (repairCap a c)=0 ∧
        (if Words.Letter.L=asLetter a then 1 else 0)=0 ∧ (if Words.Letter.R=asLetter a then 1 else 0)=0 := by decide +kernel
    have hh := hb kind _ _ hkind hsmall hcap (by omega)
    simpa only [horizontalWord,readRows,Nat.zero_add,last_asLetter,last_readRows] using hh

theorem horizontal_population_inequalities {D Y : Finset Point} (hY : IsCover D Y)
    (m : ℕ) (kind : CapKind) (hk : kind=.H212 ∨ kind=.H122 ∨ kind=.H221)
    (hshape : HasStripShape (transpose D) (m+1) kind)
    (heq : (Y.filter (fun p => p.2<3)).card=m+2) :
    selectedRow Y 2≤selectedRow Y 0 ∧ selectedRow Y 0≤selectedRow Y 1+1 ∧
    ((kind=.H122 ∨ kind=.H221) → selectedRow Y 2<selectedRow Y 0) := by
  obtain ⟨u,v,huv,hvalid,hlen,hL,hM,hR,hr,hl,hdouble⟩ := normalized_horizontal hY m kind hk hshape heq
  have hlr := lr_identity _ hvalid
  have hlm := lm_identity _ hvalid
  refine ⟨by omega,by omega,?_⟩
  intro hd
  obtain ⟨hu,hv,hl',hr'⟩ := hdouble hd
  omega

#print axioms normalized_horizontal
#print axioms horizontal_population_inequalities
end Erdos168G1
