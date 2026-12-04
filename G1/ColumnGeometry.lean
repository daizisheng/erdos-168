import G1.ColumnCertificate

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
