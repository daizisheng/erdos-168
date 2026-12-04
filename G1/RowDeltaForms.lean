import G1.RowBudgets
import G1.HorizontalBudgets

namespace Erdos168G1
open Strip Budgets

theorem head212_lengths {n : ℕ}
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2) :
    rowLength n 0=rowLength n 2+3 ∧ rowLength n 1=rowLength n 2+1 ∧
      rowLength n 2=rowLength n 3+2 := by
  have h01 := rowLength_mono n (b:=0) (c:=1) (by omega)
  have h12 := rowLength_mono n (b:=1) (c:=2) (by omega)
  have h23 := rowLength_mono n (b:=2) (c:=3) (by omega)
  unfold drop at *
  simp only [Nat.reduceAdd] at *
  omega

theorem head122_lengths {n : ℕ}
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2) :
    rowLength n 0=rowLength n 2+3 ∧ rowLength n 1=rowLength n 2+2 ∧
      rowLength n 2=rowLength n 3+2 := by
  have h01 := rowLength_mono n (b:=0) (c:=1) (by omega)
  have h12 := rowLength_mono n (b:=1) (c:=2) (by omega)
  have h23 := rowLength_mono n (b:=2) (c:=3) (by omega)
  unfold drop at *
  simp only [Nat.reduceAdd] at *
  omega

theorem head212_row_deltas {n eps : ℕ}
    (h0 : drop n 0=2) (h1 : drop n 1=1) (h2 : drop n 2=2)
    (h3 : drop n 3=1+eps) (heps : eps≤1) (c : ℕ) (hc : c<3) :
    rowDelta n 1 c=(rowColourCount n 0 c : ℤ)+
      eps*(if c=rowLength n 2%3 then 1 else 0)-
      (if c=(rowLength n 2+2)%3 then 1 else 0) ∧
    rowDelta n 2 c=(rowColourCount n 0 c+rowColourCount n 1 c : ℕ)+
      (if c=rowLength n 2%3 then 1 else 0)-
      (if c=(rowLength n 2+2)%3 then 1 else 0) := by
  obtain ⟨hl0,hl1,hl2⟩ := head212_lengths h0 h1 h2
  have hg0 : gamma n c=if c=(rowLength n 2+2)%3 then 1 else 0 := by
    simp only [gamma,h0,ite_true,hl0]
    congr 2
  have hg1 := gamma_row_cut n 1 ((c+1)%3)
  have hg2 := gamma_row_cut n 2 ((c+2)%3)
  simp only [Nat.reduceAdd,h1,h2,h3,hl1] at hg1 hg2
  have he1 : gamma (n/3^1) ((c+1)%3)=
      eps*(if c=rowLength n 2%3 then 1 else 0) := by
    rw [hg1]
    obtain rfl | rfl : eps=0 ∨ eps=1 := by omega
    all_goals norm_num
    all_goals split_ifs <;> omega
  have he2 : gamma (n/3^2) ((c+2)%3)=if c=rowLength n 2%3 then 1 else 0 := by
    rw [hg2]
    norm_num only
    split_ifs <;> omega
  unfold rowDelta
  rw [removedRows_one,removedRows_two,he1,he2,hg0]
  constructor <;> simp only [Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem head122_row_deltas {n : ℕ} (hn : 6912≤n)
    (h0 : drop n 0=1) (h1 : drop n 1=2) (h2 : drop n 2=2)
    (c : ℕ) (hc : c<3) :
    rowDelta n 1 c=(rowColourCount n 0 c : ℤ) ∧
    rowDelta n 2 c=(rowColourCount n 0 c+rowColourCount n 1 c : ℕ) := by
  obtain ⟨hl0,hl1,hl2⟩ := head122_lengths h0 h1 h2
  have hg0 : gamma n c=if c=rowLength n 2%3 then 1 else 0 := by
    simp only [gamma,h0,h1,h2,hl0]
    norm_num
  have hg1 := gamma_row_cut n 1 ((c+1)%3)
  have hg2 := gamma_row_cut n 2 ((c+2)%3)
  simp only [Nat.reduceAdd,h1,h2,hl1] at hg1 hg2
  have he1 : gamma (n/3^1) ((c+1)%3)=gamma n c := by
    rw [hg1,hg0]
    norm_num only
    split_ifs <;> omega
  have he2 : gamma (n/3^2) ((c+2)%3)=gamma n c := by
    rw [hg2,hg0]
    norm_num only
    split_ifs <;> omega
  unfold rowDelta
  rw [removedRows_one,removedRows_two,he1,he2]
  constructor <;> omega

#print axioms head212_row_deltas
#print axioms head122_row_deltas
end Erdos168G1
