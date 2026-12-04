import G1.ColumnCounts
import G1.ColumnGeometry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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
