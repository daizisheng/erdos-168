import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import G1.Staircase

/-! Modules merged into one file (to cut import overhead): ColumnCounts, ColumnCertificate, ColumnGeometry, ColumnProfile, VerticalCounts, RowCounts, HorizontalIncrements, InductionRanges. -/

-- ===== G1.ColumnCounts =====
section
namespace Erdos168G1

theorem restricted_colour_columns (n x c : ℕ) (hc : c<3) :
    restrictedCover n (colourPoints (board n) ((c+x)%3)) x 0 =
      colourPoints (board (n/2^x)) c := by
  ext p
  have hs := shifted_colour x 0 p
  simp only [Nat.mul_zero,Nat.add_zero] at hs
  have hpcol : colour p<3 := Nat.mod_lt _ (by decide)
  constructor
  · intro hp
    obtain ⟨hp,hpc⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hpc⟩ := Finset.mem_filter.mp hpc
    apply Finset.mem_filter.mpr
    refine ⟨by simpa using hp,?_⟩
    omega
  · intro hp
    obtain ⟨hp,hpc⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨by simpa using hp,?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨(shift_mem_board n x 0 p).mpr (by simpa using hp),?_⟩
    rw [hs,hpc]

def removedColumns (n x c : ℕ) : ℕ :=
    ((colourPoints (board n) c).filter (fun p => p.1<x)).card

theorem colour_columns_split (n x c : ℕ) (hc : c<3) :
    (colourPoints (board n) ((c+x)%3)).card =
      (colourPoints (board (n/2^x)) c).card + removedColumns n x ((c+x)%3) := by
  have hs := cover_split (colour_cover (board n) ((c+x)%3) (Nat.mod_lt _ (by decide))) x 0
  rw [restricted_colour_columns n x c hc] at hs
  simp only [Nat.zero_le,true_and,and_true,not_le] at hs
  exact hs.symm

theorem candidate_columns_split (n x c : ℕ) (hc : c<3)
    (hx : x≤rowLength n 3) (hrow : x<rowLength n 0)
    (hsafe : gamma (n/2^x) c ≤ (colourPoints (board (n/2^x)) c).card) :
    candidate n ((c+x)%3) = candidate (n/2^x) c + removedColumns n x ((c+x)%3) := by
  have hcount := colour_columns_split n x c hc
  have hgamma := gamma_column_shift n x c hc hx hrow
  unfold candidate
  rw [hcount,← hgamma]
  omega

#print axioms colour_columns_split
#print axioms candidate_columns_split
end Erdos168G1
end

-- ===== G1.ColumnCertificate =====
section
namespace Erdos168G1
open scoped BigOperators

/-- An exact column state. The domain is all actual rows in that column. -/
abbrev ColumnMask (h : ℕ) := Fin h → Bool

def maskCost {h : ℕ} (s : ColumnMask h) : ℕ :=
  (Finset.univ.filter (fun b => s b = true)).card

def maskValue {h : ℕ} (s : ColumnMask h) : ℕ :=
  (List.ofFn s).foldr (fun b v => b.toNat + 2*v) 0

/-- Checks exactly those original UP corners whose right point is in the new column. -/
def ColumnLegal {h k : ℕ} (s : ColumnMask h) (t : ColumnMask k) : Prop :=
  ∀ b : Fin k, ∀ hb : b.val+1 < h,
    s ⟨b.val, by omega⟩ = true ∨ s ⟨b.val+1,hb⟩ = true ∨ t b = true

instance {h k : ℕ} (s : ColumnMask h) (t : ColumnMask k) :
    Decidable (ColumnLegal s t) := inferInstanceAs (Decidable (∀ b : Fin k, _))

def ColumnShape (D : Finset Point) (w : ℕ) (height : ℕ → ℕ) : Prop :=
  ∀ a b, (a,b) ∈ D ↔ a < w ∧ b < height a

def coverMask (Y : Finset Point) (height : ℕ → ℕ) (a : ℕ) : ColumnMask (height a) :=
  fun b => decide ((a,b.val) ∈ Y)

theorem coverMask_legal {D Y : Finset Point} {w : ℕ} {height : ℕ → ℕ}
    (hshape : ColumnShape D w height) (hY : IsCover D Y)
    {a : ℕ} (ha : a+1 < w) :
    ColumnLegal (coverMask Y height a) (coverMask Y height (a+1)) := by
  intro b hb
  have h0 : (a,b.val) ∈ D := (hshape _ _).mpr ⟨by omega, by omega⟩
  have h1 : (a+1,b.val) ∈ D := (hshape _ _).mpr ⟨ha,b.isLt⟩
  have h2 : (a,b.val+1) ∈ D := (hshape _ _).mpr ⟨by omega,hb⟩
  have h := hY.2 _ _ h0 h1 h2
  simpa only [coverMask, decide_eq_true_eq] using (Or.imp_right Or.symm h)

theorem maskCost_coverMask {D Y : Finset Point} {w : ℕ} {height : ℕ → ℕ}
    (hshape : ColumnShape D w height) (hY : Y ⊆ D) (a : ℕ) :
    maskCost (coverMask Y height a) = (Y.filter (fun p => p.1 = a)).card := by
  unfold maskCost
  apply Finset.card_bij (fun b _ => (a,b.val))
  · intro b hb
    have hy : (a,b.val) ∈ Y := by
      simpa only [coverMask, decide_eq_true_eq] using (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨hy,rfl⟩
  · intro b hb c hc heq
    apply Fin.ext
    exact congrArg Prod.snd heq
  · intro p hp
    obtain ⟨hpY,hpa⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpa',hpb⟩ := (hshape p.1 p.2).mp (hY hpY)
    have hpb' : p.2 < height a := by simpa only [hpa] using hpb
    refine ⟨⟨p.2,hpb'⟩, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [coverMask, decide_eq_true_eq, ← hpa, Prod.mk.eta] using hpY
    · exact Prod.ext hpa.symm rfl

theorem cover_card_sum_columns {D Y : Finset Point} {w : ℕ} {height : ℕ → ℕ}
    (hshape : ColumnShape D w height) (hY : Y ⊆ D) :
    Y.card = ∑ a ∈ Finset.range w, maskCost (coverMask Y height a) := by
  have hm : (Y : Set Point).MapsTo Prod.fst (Finset.range w) := by
    intro p hp
    exact Finset.mem_range.mpr ((hshape _ _).mp (hY hp)).1
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro a ha
  exact (maskCost_coverMask hshape hY a).symm

/-- The certificate contains only inequalities, not an optimizer or a claimed answer. -/
structure ColumnLowerCertificate (w : ℕ) (height : ℕ → ℕ) (bound : ℕ) where
  potential : (a : ℕ) → ColumnMask (height a) → ℕ
  initial : ∀ s, potential 0 s ≤ maskCost s
  step : ∀ a, a+1 < w → ∀ s t, ColumnLegal s t →
    potential (a+1) t ≤ potential a s + maskCost t
  terminal : ∀ s, bound ≤ potential (w-1) s

theorem column_certificate_sound {D Y : Finset Point} {w bound : ℕ}
    {height : ℕ → ℕ} (hw : 0 < w) (hshape : ColumnShape D w height)
    (cert : ColumnLowerCertificate w height bound) (hY : IsCover D Y) :
    bound ≤ Y.card := by
  have hpath : ∀ a, a < w →
      cert.potential a (coverMask Y height a) ≤
        ∑ i ∈ Finset.range (a+1), maskCost (coverMask Y height i) := by
    intro a
    induction a with
    | zero =>
      intro ha
      simpa only [Nat.zero_add, Finset.sum_range_one] using cert.initial (coverMask Y height 0)
    | succ a ih =>
      intro ha
      have hi := ih (by omega)
      have hs := cert.step a ha _ _ (coverMask_legal hshape hY ha)
      rw [Finset.sum_range_succ]
      omega
  have ht := cert.terminal (coverMask Y height (w-1))
  have hp := hpath (w-1) (by omega)
  have heq : w-1+1 = w := by omega
  rw [heq] at hp
  rw [cover_card_sum_columns hshape hY.1]
  exact ht.trans hp

#print axioms column_certificate_sound
end Erdos168G1
end

-- ===== G1.ColumnGeometry =====
section
namespace Erdos168G1

def colSize (n a : ℕ) : ℕ :=
  if n / 2^a = 0 then 0 else Nat.log 3 (n / 2^a) + 1

theorem col_mem_iff (n a b : ℕ) : (a,b) ∈ board n ↔ b < colSize n a := by
  rw [mem_board]
  change 2^a * 3^b ≤ n ↔ b < colSize n a
  rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le (by positivity : 0 < 2^a)]
  unfold colSize
  split_ifs with h
  · rw [h]
    have : 0 < 3^b := by positivity
    omega
  · exact (Nat.le_log_iff_pow_le (by decide) h).symm.trans (by omega)

/-- `colSize n a = c` from explicit power bounds, so that a numeric check needs no `Nat.log`. -/
theorem colSize_eq_of_bounds {n a c : ℕ}
    (h : n / 2^a < 3^c ∧ (c = 0 ∨ 3^(c-1) ≤ n / 2^a)) : colSize n a = c := by
  obtain ⟨hlt,hge⟩ := h
  unfold colSize
  split_ifs with hz
  · rcases hge with hc|hc
    · exact hc.symm
    · have : 0 < 3^(c-1) := by positivity
      omega
  · have hc : c ≠ 0 := by rintro rfl; rw [pow_zero] at hlt; exact hz (Nat.lt_one_iff.mp hlt)
    have hl : Nat.log 3 (n / 2^a) = c-1 := by
      rw [Nat.log_eq_iff (Or.inr ⟨by decide,hz⟩)]
      rcases hge with hc'|hc'
      · exact absurd hc' hc
      · exact ⟨hc', by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hc)]⟩
    omega

theorem board_column_shape (n : ℕ) :
    ColumnShape (board n) (Nat.log 2 n+1) (colSize n) := by
  intro a b
  constructor
  · intro hp
    refine ⟨?_, (col_mem_iff n a b).mp hp⟩
    have h := mem_board.mp hp
    have hpow : 2^a ≤ n := (Nat.le_mul_of_pos_right _ (by positivity)).trans h
    exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hpow)
  · rintro ⟨ha,hb⟩
    exact (col_mem_iff n a b).mpr hb

theorem board_column_shape_of_heights (n w : ℕ) (height : ℕ → ℕ)
    (hw : w = Nat.log 2 n+1)
    (hh : ∀ a : Fin w, height a.val = colSize n a.val) :
    ColumnShape (board n) w height := by
  intro a b
  rw [board_column_shape n a b, ← hw]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨ha, by simpa only [hh ⟨a,ha⟩] using hb⟩
  · rintro ⟨ha,hb⟩
    exact ⟨ha, by simpa only [hh ⟨a,ha⟩] using hb⟩

theorem certificate_g1 {n w : ℕ} {height : ℕ → ℕ}
    (hw : w = Nat.log 2 n+1)
    (hh : ∀ a : Fin w, height a.val = colSize n a.val)
    (cert : ColumnLowerCertificate w height (g n)) : G1At n := by
  refine ⟨g_upper n, ?_⟩
  intro Y hY
  exact column_certificate_sound (by omega)
    (board_column_shape_of_heights n w height hw hh) cert hY

end Erdos168G1
end

-- ===== G1.ColumnProfile =====
section
namespace Erdos168G1
open scoped BigOperators

def columnColourCount (n a c : ℕ) : ℕ :=
  ((board n).filter (fun p => p.1=a ∧ colour p=c)).card

theorem columnColourCount_eq (n a c : ℕ) : columnColourCount n a c =
    ((Finset.range (colSize n a)).filter (fun b => (a+2*b)%3=c)).card := by
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    obtain ⟨hp,ha,hc⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨?_,?_⟩
    · apply Finset.mem_range.mpr
      have he : (a,p.2)=p := by apply Prod.ext <;> simp_all
      apply (col_mem_iff n _ _).mp
      simpa only [he] using hp
    · simpa only [colour,ha] using hc
  · intro p hp q hq he
    have ha := (Finset.mem_filter.mp hp).2.1
    have ha' := (Finset.mem_filter.mp hq).2.1
    apply Prod.ext (by omega) he
  · intro b hb
    obtain ⟨hb,hc⟩ := Finset.mem_filter.mp hb
    refine ⟨(a,b),Finset.mem_filter.mpr ⟨?_,rfl,hc⟩,rfl⟩
    exact (col_mem_iff n _ _).mpr (Finset.mem_range.mp hb)

theorem columnColourCount_formula (n a c : ℕ) (hc : c<3) :
    columnColourCount n a c = (colSize n a+2-(2*c+a)%3)/3 := by
  rw [columnColourCount_eq]
  have he : ((Finset.range (colSize n a)).filter (fun b => (a+2*b)%3=c)) =
      (Finset.range (colSize n a)).filter (fun b => b%3=(2*c+a)%3) := by
    ext b
    simp only [Finset.mem_filter]
    have hr : ∀ x y z : Fin 3, (x.val+2*y.val)%3=z.val ↔ y.val=(2*z.val+x.val)%3 := by decide
    have hv := hr ⟨a%3,Nat.mod_lt _ (by decide)⟩ ⟨b%3,Nat.mod_lt _ (by decide)⟩ ⟨c,hc⟩
    have hm : (a+2*b)%3=(a%3+2*(b%3))%3 := by omega
    have hm' : (2*c+a)%3=(2*c+a%3)%3 := by omega
    rw [hm,hm']
    exact and_congr_right (fun _ => hv)
  rw [he]
  exact residueCount_formula _ _ (Nat.mod_lt _ (by decide))

theorem removedColumns_sum (n x c : ℕ) :
    removedColumns n x c = ∑ a∈Finset.range x, columnColourCount n a c := by
  let S := (colourPoints (board n) c).filter (fun p => p.1<x)
  have hm : (S : Set Point).MapsTo Prod.fst (Finset.range x) := by
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hs := Finset.card_eq_sum_card_fiberwise hm
  change S.card = _
  rw [hs]
  apply Finset.sum_congr rfl
  intro a ha
  unfold columnColourCount
  congr 1
  ext p
  simp only [S,colourPoints,Finset.mem_filter]
  have ha' := Finset.mem_range.mp ha
  constructor
  · rintro ⟨⟨⟨hp,hc⟩,hx⟩,he⟩
    exact ⟨hp,he,hc⟩
  · rintro ⟨hp,he,hc⟩
    exact ⟨⟨⟨hp,hc⟩,by omega⟩,he⟩

theorem removedColumns_one (n c : ℕ) : removedColumns n 1 c=columnColourCount n 0 c := by
  rw [removedColumns_sum,Finset.sum_range_one]

theorem removedColumns_two (n c : ℕ) :
    removedColumns n 2 c=columnColourCount n 0 c+columnColourCount n 1 c := by
  rw [removedColumns_sum,show 2=1+1 from rfl,Finset.sum_range_succ,Finset.sum_range_one]

theorem col_positive {n a : ℕ} (h : 2^a≤n) : 0<colSize n a := by
  apply (col_mem_iff n a 0).mp
  apply mem_board.mpr
  simpa [weight] using h

theorem col_last {n a : ℕ} (h : 0<colSize n a) : 2^a*3^(colSize n a-1)≤n := by
  change weight (a,colSize n a-1)≤n
  apply mem_board.mp
  apply (col_mem_iff n _ _).mpr
  omega

theorem col_out (n a : ℕ) : n<2^a*3^(colSize n a) := by
  apply Nat.lt_of_not_ge
  intro h
  have hm := (col_mem_iff n a (colSize n a)).mp (mem_board.mpr h)
  omega

theorem col_gap {n a j k : ℕ} (hn : 2^(a+j)≤n)
    (hlo : 3^k≤2^j) (hhi : 2^j<3^(k+1)) :
    colSize n (a+j)+k≤colSize n a ∧ colSize n a≤colSize n (a+j)+k+1 := by
  have hp := col_positive hn
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have hl := col_last hp
  have hu := col_out n (a+j)
  rw [hr] at hl hu ⊢
  simp only [Nat.succ_sub_one] at hl
  have hl' : 2^a*3^(r+k)≤n := by
    calc
      2^a*3^(r+k)=(2^a*3^r)*3^k := by rw [Nat.pow_add]; ring
      _ ≤ (2^a*3^r)*2^j := Nat.mul_le_mul_left _ hlo
      _ = 2^(a+j)*3^r := by rw [Nat.pow_add]; ring
      _ ≤ n := hl
  have hmem := (col_mem_iff n a (r+k)).mp (mem_board.mpr hl')
  have hh' : n<2^a*3^(r+1+k+1) := by
    calc
      n<2^(a+j)*3^(r+1) := hu
      _ = (2^a*3^(r+1))*2^j := by rw [Nat.pow_add]; ring
      _ < (2^a*3^(r+1))*3^(k+1) := Nat.mul_lt_mul_of_pos_left hhi (by positivity)
      _ = 2^a*3^(r+1+k+1) := by rw [show r+1+k+1=(r+1)+(k+1) by omega,Nat.pow_add]; ring
  have hnot : ¬ r+1+k+1<colSize n a := by
    intro hh
    have hx := mem_board.mp ((col_mem_iff n _ _).mpr hh)
    change 2^a*3^(r+1+k+1)≤n at hx
    omega
  omega

theorem vertical_shapes {n : ℕ} (hn : 256≤n) : ∃ k,
    colSize n 0=k+1 ∧
      ((colSize n 1=k ∧ colSize n 2+1=k) ∨
       (colSize n 1=k ∧ colSize n 2=k) ∨
       (colSize n 1=k+1 ∧ colSize n 2=k)) := by
  have h01 := col_gap (n:=n) (a:=0) (j:=1) (k:=0) (by norm_num; omega) (by decide) (by decide)
  have h12 := col_gap (n:=n) (a:=1) (j:=1) (k:=0) (by norm_num; omega) (by decide) (by decide)
  have h02 := col_gap (n:=n) (a:=0) (j:=2) (k:=1) (by norm_num; omega) (by decide) (by decide)
  have hp := col_positive (n:=n) (a:=2) (by norm_num; omega)
  simp only [Nat.reduceAdd,Nat.add_zero] at h01 h12 h02
  refine ⟨colSize n 0-1,?_,?_⟩ <;> omega

#print axioms columnColourCount_formula
#print axioms vertical_shapes
end Erdos168G1
end

-- ===== G1.VerticalCounts =====
section
namespace Erdos168G1

theorem gamma_le_colour (n c : ℕ) : gamma n c≤(colourPoints (board n) c).card := by
  by_cases hd : drop n 0=2
  · by_cases hc : c=(rowLength n 0-1)%3
    · have hl : 0<rowLength n 0 := by unfold drop at hd; omega
      have hp : (rowLength n 0-1,0)∈colourPoints (board n) c := by
        apply Finset.mem_filter.mpr
        refine ⟨(board_rows n _ _).mpr (by omega),?_⟩
        simpa only [colour,Nat.mul_zero,Nat.add_zero] using hc.symm
      have hpos := Finset.card_pos.mpr ⟨_,hp⟩
      have hg : gamma n c=1 := by simp [gamma,hd,hc]
      rw [hg]
      omega
    · simp [gamma,hd,hc]
  · by_cases hh : drop n 0=1 ∧ drop n 1=2 ∧ drop n 2=2
    · by_cases hc : c=rowLength n 0%3
      · have hl : 3≤rowLength n 0 := by
          have h0 := hh.1
          have h1 := hh.2.1
          unfold drop at h0 h1
          simp only [Nat.reduceAdd] at h0 h1
          omega
        have hp : (rowLength n 0-3,0)∈colourPoints (board n) c := by
          apply Finset.mem_filter.mpr
          refine ⟨(board_rows n _ _).mpr (by omega),?_⟩
          simp only [colour,Nat.mul_zero,Nat.add_zero]
          omega
        have hpos := Finset.card_pos.mpr ⟨_,hp⟩
        have hg : gamma n c=1 := by simp [gamma,hd,hh,hc]
        rw [hg]
        omega
      · simp [gamma,hd,hh,hc]
    · simp [gamma,hd,hh]

theorem vertical_raw_counts (n k c : ℕ) (hc : c<3)
    (h0 : colSize n 0=k+1) (h2 : colSize n 2=k)
    (h1 : colSize n 1=k ∨ colSize n 1=k+1) :
    k≤removedColumns n 3 c ∧ removedColumns n 3 c≤k+1 := by
  rw [removedColumns_sum]
  simp only [show 3=2+1 from rfl,Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add]
  rw [columnColourCount_formula n 0 c hc,columnColourCount_formula n 1 c hc,
    columnColourCount_formula n 2 c hc,h0,h2]
  have hcases : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases h1 with h1 | h1 <;> rw [h1] <;>
    (rcases hcases with rfl | rfl | rfl) <;> norm_num <;> omega

theorem vertical_A_counts (n k c : ℕ) (hc : c<3) (hk : 1≤k)
    (h0 : colSize n 0=k+1) (h1 : colSize n 1=k) (h2 : colSize n 2+1=k) :
    removedColumns n 3 c=k := by
  rw [removedColumns_sum]
  simp only [show 3=2+1 from rfl,Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add]
  rw [columnColourCount_formula n 0 c hc,columnColourCount_formula n 1 c hc,
    columnColourCount_formula n 2 c hc,h0,h1]
  have hcases : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases hcases with rfl | rfl | rfl <;> norm_num <;> omega

theorem vertical_increment (n k : ℕ) (hn : 55296<n)
    (hcounts : ∀ c, c<3 → k≤removedColumns n 3 c ∧ removedColumns n 3 c≤k+1) :
    g (n/8)+k≤g n ∧ g n≤g (n/8)+k+1 := by
  have hx : 3≤rowLength n 3 := by
    have hl := row_positive (n:=n) (b:=3) (by norm_num; omega)
    have hp : (2,3)∈board n := by apply mem_board.mpr; norm_num [weight]; omega
    have := (board_rows n 2 3).mp hp
    omega
  have hrow : 3<rowLength n 0 := by
    have hp : (3,0)∈board n := by apply mem_board.mpr; norm_num [weight]; omega
    exact (board_rows n _ _).mp hp
  have he (c : ℕ) (hc : c<3) := candidate_columns_split n 3 c hc hx hrow (gamma_le_colour (n/2^3) c)
  have he0 := he 0 (by decide)
  have he1 := he 1 (by decide)
  have he2 := he 2 (by decide)
  have hc0 := hcounts 0 (by decide)
  have hc1 := hcounts 1 (by decide)
  have hc2 := hcounts 2 (by decide)
  norm_num at he0 he1 he2
  unfold g
  omega

#print axioms gamma_le_colour
#print axioms vertical_increment
end Erdos168G1
end

-- ===== G1.RowCounts =====
section
namespace Erdos168G1
open scoped BigOperators

theorem restricted_colour_rows (n y c : ℕ) (hc : c<3) :
    restrictedCover n (colourPoints (board n) ((c+2*y)%3)) 0 y =
      colourPoints (board (n/3^y)) c := by
  ext p
  have hs := shifted_colour 0 y p
  simp only [Nat.add_zero] at hs
  have hpcol : colour p<3 := Nat.mod_lt _ (by decide)
  constructor
  · intro hp
    obtain ⟨hp,hpc⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hpc⟩ := Finset.mem_filter.mp hpc
    apply Finset.mem_filter.mpr
    refine ⟨by simpa using hp,?_⟩
    omega
  · intro hp
    obtain ⟨hp,hpc⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨by simpa using hp,?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨(shift_mem_board n 0 y p).mpr (by simpa using hp),?_⟩
    rw [hs,hpc]

def removedRows (n y c : ℕ) : ℕ :=
  ((colourPoints (board n) c).filter (fun p => p.2<y)).card

theorem colour_rows_split (n y c : ℕ) (hc : c<3) :
    (colourPoints (board n) ((c+2*y)%3)).card =
      (colourPoints (board (n/3^y)) c).card+removedRows n y ((c+2*y)%3) := by
  have hs := cover_split (colour_cover (board n) ((c+2*y)%3) (Nat.mod_lt _ (by decide))) 0 y
  rw [restricted_colour_rows n y c hc] at hs
  simp only [Nat.zero_le,true_and,and_true,not_le] at hs
  exact hs.symm

theorem candidate_rows_split (n y c : ℕ) (hc : c<3) :
    (candidate n ((c+2*y)%3) : ℤ) = candidate (n/3^y) c+
      (removedRows n y ((c+2*y)%3) : ℤ)+gamma (n/3^y) c-gamma n ((c+2*y)%3) := by
  have hh := colour_rows_split n y c hc
  have hp := gamma_le_colour n ((c+2*y)%3)
  have hq := gamma_le_colour (n/3^y) c
  unfold candidate
  omega

theorem removedRows_sum (n y c : ℕ) :
    removedRows n y c=∑ b∈Finset.range y, rowColourCount n b c := by
  let S := (colourPoints (board n) c).filter (fun p => p.2<y)
  have hm : (S : Set Point).MapsTo Prod.snd (Finset.range y) := by
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hs := Finset.card_eq_sum_card_fiberwise hm
  change S.card=_
  rw [hs]
  apply Finset.sum_congr rfl
  intro b hb
  unfold rowColourCount
  congr 1
  ext p
  simp only [S,colourPoints,Finset.mem_filter]
  have hb' := Finset.mem_range.mp hb
  constructor
  · rintro ⟨⟨⟨hp,hc⟩,hy⟩,he⟩
    exact ⟨hp,he,hc⟩
  · rintro ⟨hp,he,hc⟩
    exact ⟨⟨⟨hp,hc⟩,by omega⟩,he⟩

theorem removedRows_one (n c : ℕ) : removedRows n 1 c=rowColourCount n 0 c := by
  rw [removedRows_sum,Finset.sum_range_one]

theorem removedRows_two (n c : ℕ) :
    removedRows n 2 c=rowColourCount n 0 c+rowColourCount n 1 c := by
  rw [removedRows_sum,show 2=1+1 from rfl,Finset.sum_range_succ,Finset.sum_range_one]

theorem removedRows_three (n c : ℕ) :
    removedRows n 3 c=rowColourCount n 0 c+rowColourCount n 1 c+rowColourCount n 2 c := by
  rw [removedRows_sum,show 3=2+1 from rfl,Finset.sum_range_succ,
    show 2=1+1 from rfl,Finset.sum_range_succ,Finset.sum_range_one]

#print axioms candidate_rows_split
end Erdos168G1
end

-- ===== G1.HorizontalIncrements =====
section
namespace Erdos168G1

theorem raw_three_rows (n c : ℕ) (hc : c<3) :
    (candidate n c : ℤ)=(candidate (n/27) c : ℤ)+
      (rowColourCount n 0 c+rowColourCount n 1 c+rowColourCount n 2 c : ℕ)+
      gamma (n/27) c-gamma n c := by
  have hh := candidate_rows_split n 3 c hc
  have hm : (c+2*3)%3=c := by omega
  rw [hm,removedRows_three] at hh
  simpa only [show 3^3=27 from rfl] using hh

theorem horizontal_121_221_candidate {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=1 ∨ drop n 0=2) (h1 : drop n 1=2) (h2 : drop n 2=1)
    (c : ℕ) (hc : c<3) : candidate n c=candidate (n/27) c+rowLength n 2+2 := by
  have h3 := head121_221_tail hn h1 h2
  have h01 := rowLength_mono n (b:=0) (c:=1) (by omega)
  have h12 := rowLength_mono n (b:=1) (c:=2) (by omega)
  have h23 := rowLength_mono n (b:=2) (c:=3) (by omega)
  have hp : 3≤rowLength n 2 := by
    have hh := (board_rows n 2 2).mp (mem_board.mpr (by norm_num [weight]; omega))
    omega
  have he := raw_three_rows n c hc
  rw [rowColourCount_formula n 0 c hc,rowColourCount_formula n 1 c hc,
    rowColourCount_formula n 2 c hc] at he
  have hgc := gamma_row_cut n 3 c
  simp only [show 3^3=27 from rfl,h3,ite_true] at hgc
  rw [hgc] at he
  rcases h0 with h0 | h0
  · have hgp : gamma n c=0 := by simp [gamma,h0,h1,h2]
    rw [hgp] at he
    have hl0 : rowLength n 0=rowLength n 2+3 := by unfold drop at h0 h1; simp only [Nat.reduceAdd] at *; omega
    have hl1 : rowLength n 1=rowLength n 2+2 := by unfold drop at h1; simp only [Nat.reduceAdd] at *; omega
    have hl3 : rowLength n 3=rowLength n 2-1 := by unfold drop at h2; simp only [Nat.reduceAdd] at h2; omega
    rw [hl0,hl1,hl3] at he
    clear * - he hp hc
    obtain rfl | rfl | rfl : c=0 ∨ c=1 ∨ c=2 := by omega
    all_goals norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.sub_zero] at he
    all_goals split_ifs at he <;> omega
  · have hgp : gamma n c=if c=(rowLength n 0-1)%3 then 1 else 0 := by simp only [gamma,h0,ite_true]
    rw [hgp] at he
    have hl0 : rowLength n 0=rowLength n 2+4 := by unfold drop at h0 h1; simp only [Nat.reduceAdd] at *; omega
    have hl1 : rowLength n 1=rowLength n 2+2 := by unfold drop at h1; simp only [Nat.reduceAdd] at *; omega
    have hl3 : rowLength n 3=rowLength n 2-1 := by unfold drop at h2; simp only [Nat.reduceAdd] at h2; omega
    rw [hl0,hl1,hl3] at he
    clear * - he hp hc
    obtain rfl | rfl | rfl : c=0 ∨ c=1 ∨ c=2 := by omega
    all_goals norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.sub_zero] at he
    all_goals split_ifs at he <;> omega

theorem horizontal_122_candidate {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (c : ℕ) (hc : c<3) :
    candidate n c=candidate (n/27) c+rowLength n 2+1+
      (if c=(rowLength n 2+2)%3 then 1 else 0) := by
  obtain ⟨h3,h4,h5⟩ := head122_tail hn h0 h1 h2
  have h01 := rowLength_mono n (b:=0) (c:=1) (by omega)
  have h12 := rowLength_mono n (b:=1) (c:=2) (by omega)
  have h23 := rowLength_mono n (b:=2) (c:=3) (by omega)
  have hp : 3≤rowLength n 2 := by
    have hh := (board_rows n 2 2).mp (mem_board.mpr (by norm_num [weight]; omega))
    omega
  have hl0 : rowLength n 0=rowLength n 2+3 := by unfold drop at h0 h1; simp only [Nat.reduceAdd] at *; omega
  have hl1 : rowLength n 1=rowLength n 2+2 := by unfold drop at h1; simp only [Nat.reduceAdd] at *; omega
  have hgc : gamma (n/27) c=0 := by
    have hh := gamma_row_cut n 3 c
    simpa [h3,h4,h5] using hh
  have hgp : gamma n c=if c=(rowLength n 2+3)%3 then 1 else 0 := by simp [gamma,h0,h1,h2,hl0]
  have he := raw_three_rows n c hc
  rw [rowColourCount_formula n 0 c hc,rowColourCount_formula n 1 c hc,
    rowColourCount_formula n 2 c hc,hl0,hl1,hgc,hgp] at he
  clear * - he hp hc
  obtain rfl | rfl | rfl : c=0 ∨ c=1 ∨ c=2 := by omega
  all_goals norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.sub_zero] at he
  all_goals split_ifs at he ⊢ <;> omega

theorem horizontal_212_raw {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (c : ℕ) (hc : c<3) :
    candidate n c=rowLength n 2+1+(colourPoints (board (n/27)) c).card := by
  have h01 := rowLength_mono n (b:=0) (c:=1) (by omega)
  have h12 := rowLength_mono n (b:=1) (c:=2) (by omega)
  have hl0 : rowLength n 0=rowLength n 2+3 := by unfold drop at h0 h1; simp only [Nat.reduceAdd] at *; omega
  have hl1 : rowLength n 1=rowLength n 2+1 := by unfold drop at h1; simp only [Nat.reduceAdd] at *; omega
  have hgp : gamma n c=if c=(rowLength n 2+2)%3 then 1 else 0 := by
    simp only [gamma,h0,ite_true]
    rw [hl0]
    congr 2
  have he := raw_three_rows n c hc
  have hsafe := gamma_le_colour (n/27) c
  rw [rowColourCount_formula n 0 c hc,rowColourCount_formula n 1 c hc,
    rowColourCount_formula n 2 c hc,hl0,hl1,hgp] at he
  unfold candidate at he ⊢
  clear * - he hsafe hc
  obtain rfl | rfl | rfl : c=0 ∨ c=1 ∨ c=2 := by omega
  all_goals norm_num only [Nat.reduceMul,Nat.reduceMod,Nat.sub_zero] at he
  all_goals split_ifs at he <;> omega

#print axioms horizontal_121_221_candidate
#print axioms horizontal_212_raw
end Erdos168G1
end

-- ===== G1.InductionRanges =====
section
namespace Erdos168G1

def inductionCuts : List Point :=
  [(1,0),(2,0),(3,0),(0,1),(0,2),(0,3),(0,4),(1,4)]

theorem induction_cut_in_range (n : ℕ) (hn : 55296<n) (p : Point)
    (hp : p∈inductionCuts) : 256≤n/(2^p.1*3^p.2) ∧ n/(2^p.1*3^p.2)<n := by
  simp only [inductionCuts,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num <;> omega

theorem q11_above_short_recurrence (n : ℕ) (hn : 55296<n) : 6912≤n/6 := by omega

theorem large_row_bounds (n : ℕ) (hn : 55296<n) :
    13≤rowLength n 2 ∧ 9≤rowLength n 4 ∧ 8≤rowLength n 5 := by
  have h2 : 12<rowLength n 2 := by
    apply (board_rows n 12 2).mp
    apply mem_board.mpr
    norm_num [weight]
    omega
  have h4 : 8<rowLength n 4 := by
    apply (board_rows n 8 4).mp
    apply mem_board.mpr
    norm_num [weight]
    omega
  have h5 : 7<rowLength n 5 := by
    apply (board_rows n 7 5).mp
    apply mem_board.mpr
    norm_num [weight]
    omega
  omega

#print axioms induction_cut_in_range
end Erdos168G1
end
