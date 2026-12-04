import G1.ActualStripBound
import G1.VerticalCounts

namespace Erdos168G1
open Strip

theorem column_shape {n h : ℕ} {kind : CapKind}
    (hh : ∀ a<3, colSize n a=h+capExtra kind a) : HasStripShape (board n) h kind := by
  intro a ha b
  rw [col_mem_iff,hh a ha]

theorem shape_A {n k : ℕ} (hk : 0<k) (h0 : colSize n 0=k+1)
    (h1 : colSize n 1=k) (h2 : colSize n 2+1=k) : HasStripShape (board n) (k-1) .A := by
  apply column_shape
  intro a ha
  obtain rfl | rfl | rfl : a=0 ∨ a=1 ∨ a=2 := by omega
  · simp only [capExtra]; omega
  · simp only [capExtra]; omega
  · simp only [capExtra]; omega

theorem shape_B {n k : ℕ} (h0 : colSize n 0=k+1)
    (h1 : colSize n 1=k) (h2 : colSize n 2=k) : HasStripShape (board n) k .B := by
  apply column_shape
  intro a ha
  obtain rfl | rfl | rfl : a=0 ∨ a=1 ∨ a=2 := by omega
  · simpa [capExtra] using h0
  · simpa [capExtra] using h1
  · simpa [capExtra] using h2

theorem shape_C {n k : ℕ} (h0 : colSize n 0=k+1)
    (h1 : colSize n 1=k+1) (h2 : colSize n 2=k) : HasStripShape (board n) k .C := by
  apply column_shape
  intro a ha
  obtain rfl | rfl | rfl : a=0 ∨ a=1 ∨ a=2 := by omega
  · simpa [capExtra] using h0
  · simpa [capExtra] using h1
  · simpa [capExtra] using h2

theorem vertical_A_increment (n k : ℕ) (hn : 55296<n)
    (hcounts : ∀ c, c<3 → removedColumns n 3 c=k) : g n=g (n/8)+k := by
  have hx : 3≤rowLength n 3 := by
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
  rw [hcounts 0 (by decide)] at he0
  rw [hcounts 1 (by decide)] at he1
  rw [hcounts 2 (by decide)] at he2
  norm_num at he0 he1 he2
  unfold g
  omega

/-- Any failure, before choosing an extremum or normalizing it, has a literal
B/C original column strip, exact minimum cost, and a minimum Q30 restriction. -/
theorem vertical_failure {n : ℕ} {Y : Finset Point}
    (hn : 55296<n) (hY : IsCover (board n) Y) (hfail : Y.card<g n)
    (hg : G1At (n/8)) : ∃ k,
      0<k ∧ colSize n 0=k+1 ∧ colSize n 2=k ∧
      (HasStripShape (board n) k .B ∨ HasStripShape (board n) k .C) ∧
      Y.card+1=g n ∧ (restrictedCover n Y 3 0).card=g (n/8) ∧
      (Y.filter (fun p => p.1<3)).card=k ∧ g n=g (n/8)+k+1 := by
  obtain ⟨k,h0,hA | hB | hC⟩ := vertical_shapes (by omega : 256≤n)
  · have hp := col_positive (n:=n) (a:=2) (by norm_num; omega)
    have hk : 1<k := by omega
    have hs := actual_capped_strip_lower hY (by omega : 0<k-1) (shape_A (by omega) h0 hA.1 hA.2)
    simp only [capOffset] at hs
    have hs' : k≤(Y.filter (fun p => p.1<3)).card := by omega
    have he := vertical_A_increment n k hn (fun c hc => vertical_A_counts n k c hc (by omega) h0 hA.1 hA.2)
    have hf := no_failure_of_exact_strip (x:=3) (y:=0) (k:=k) hY
      (by simpa using hg) (by simpa only [Nat.zero_le,and_true,not_le] using hs')
      (by simpa using le_of_eq he)
    omega
  · have hp := col_positive (n:=n) (a:=2) (by norm_num; omega)
    have hk : 0<k := by omega
    have hshape := shape_B h0 hB.1 hB.2
    have hs := actual_capped_strip_lower hY hk hshape
    have hi := vertical_increment n k hn (fun c hc => vertical_raw_counts n k c hc h0 hB.2 (Or.inl hB.1))
    have hf := first_failure_split (x:=3) (y:=0) (k:=k) hY hfail
      (by simpa using hg) (by simpa only [capOffset,Nat.add_zero,Nat.zero_le,and_true,not_le] using hs)
      (by simpa using hi.2)
    refine ⟨k,hk,h0,hB.2,Or.inl hshape,?_⟩
    simpa only [Nat.pow_zero,Nat.mul_one,show 2^3=8 from rfl,Nat.zero_le,and_true,not_le] using hf
  · have hp := col_positive (n:=n) (a:=2) (by norm_num; omega)
    have hk : 0<k := by omega
    have hshape := shape_C h0 hC.1 hC.2
    have hs := actual_capped_strip_lower hY hk hshape
    have hi := vertical_increment n k hn (fun c hc => vertical_raw_counts n k c hc h0 hC.2 (Or.inr hC.1))
    have hf := first_failure_split (x:=3) (y:=0) (k:=k) hY hfail
      (by simpa using hg) (by simpa only [capOffset,Nat.add_zero,Nat.zero_le,and_true,not_le] using hs)
      (by simpa using hi.2)
    refine ⟨k,hk,h0,hC.2,Or.inr hshape,?_⟩
    simpa only [Nat.pow_zero,Nat.mul_one,show 2^3=8 from rfl,Nat.zero_le,and_true,not_le] using hf

#print axioms vertical_failure
end Erdos168G1
