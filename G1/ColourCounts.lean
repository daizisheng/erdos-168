import G1.Restrictions

namespace Erdos168G1

def residueCount (n r : ℕ) : ℕ := ((Finset.range n).filter (fun a => a%3=r)).card

theorem residueCount_succ (n r : ℕ) :
    residueCount (n+1) r = residueCount n r + if n%3=r then 1 else 0 := by
  unfold residueCount
  rw [Finset.range_add_one,Finset.filter_insert]
  by_cases hc : n%3=r
  · simp [hc,Finset.mem_filter,Finset.mem_range]
  · simp [hc]

theorem residueCount_formula (n r : ℕ) (hr : r<3) :
    residueCount n r = (n+2-r)/3 := by
  induction n with
  | zero => simp [residueCount]; omega
  | succ n ih =>
    rw [residueCount_succ,ih]
    split_ifs <;> omega

def rowColourCount (n b c : ℕ) : ℕ :=
  ((board n).filter (fun p => p.2=b ∧ colour p=c)).card

theorem rowColourCount_eq (n b c : ℕ) :
    rowColourCount n b c =
      ((Finset.range (rowLength n b)).filter (fun a => (a+2*b)%3=c)).card := by
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨hp,hb,hc⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      have he : (p.1,b)=p := by apply Prod.ext <;> simp_all
      apply (board_rows n _ _).mp
      simpa only [he] using hp
    · simpa only [colour,hb] using hc
  · intro p hp q hq he
    have hb := (Finset.mem_filter.mp hp).2.1
    have hb' := (Finset.mem_filter.mp hq).2.1
    apply Prod.ext he
    omega
  · intro a ha
    obtain ⟨ha,hc⟩ := Finset.mem_filter.mp ha
    refine ⟨(a,b),Finset.mem_filter.mpr ⟨?_,rfl,hc⟩,rfl⟩
    exact (board_rows n _ _).mpr (Finset.mem_range.mp ha)

theorem rowColourCount_formula (n b c : ℕ) (hc : c<3) :
    rowColourCount n b c =
      (rowLength n b+2-((c+3-(2*b)%3)%3))/3 := by
  rw [rowColourCount_eq]
  have he : ((Finset.range (rowLength n b)).filter (fun a => (a+2*b)%3=c)) =
      (Finset.range (rowLength n b)).filter (fun a => a%3=(c+3-(2*b)%3)%3) := by
    ext a
    simp only [Finset.mem_filter]
    have hres : ∀ x y z : Fin 3,
        (x.val+y.val)%3=z.val ↔ x.val=(z.val+3-y.val)%3 := by decide
    rw [Nat.add_mod]
    exact and_congr_right (fun _ => hres
      ⟨a%3,Nat.mod_lt _ (by decide)⟩ ⟨(2*b)%3,Nat.mod_lt _ (by decide)⟩ ⟨c,hc⟩)
  rw [he]
  exact residueCount_formula _ _ (Nat.mod_lt _ (by decide))

#print axioms rowColourCount_formula
end Erdos168G1
