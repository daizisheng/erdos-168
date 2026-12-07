import G1.Certificates
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
-- The linters only inspect tactic style; these files are generated.
set_option linter.all false

-- ===== cutoff 256 =====
namespace Erdos168G1.BaseData
def h256 : ℕ → ℕ
  | 0 => 6
  | 1 => 5
  | 2 => 4
  | 3 => 4
  | 4 => 3
  | 5 => 2
  | 6 => 2
  | 7 => 1
  | 8 => 1
  | _ => 0
def tree256_0 : PotentialTree 6 :=
  potential_tree% 6 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6"
def tree256_1 : PotentialTree 5 :=
  potential_tree% 5 "3,3,4,4,3,4,4,4,4,4,5,5,4,5,5,5,3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5"
def tree256_2 : PotentialTree 4 :=
  potential_tree% 4 "5,5,5,6,5,6,6,6,5,5,6,6,6,6,6,7"
def tree256_3 : PotentialTree 4 :=
  potential_tree% 4 "6,6,6,7,6,7,7,8,7,7,7,8,7,8,8,9"
def tree256_4 : PotentialTree 3 :=
  potential_tree% 3 "7,7,8,8,7,8,8,9"
def tree256_5 : PotentialTree 2 :=
  potential_tree% 2 "8,8,8,9"
def tree256_6 : PotentialTree 2 :=
  potential_tree% 2 "8,9,9,10"
def tree256_7 : PotentialTree 1 :=
  potential_tree% 1 "9,9"
def tree256_8 : PotentialTree 1 :=
  potential_tree% 1 "9,10"
def trees256 : (a : ℕ) → PotentialTree (h256 a)
  | 0 => tree256_0
  | 1 => tree256_1
  | 2 => tree256_2
  | 3 => tree256_3
  | 4 => tree256_4
  | 5 => tree256_5
  | 6 => tree256_6
  | 7 => tree256_7
  | 8 => tree256_8
  | _+9 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_256 : G1At 256 := by
  have hh : ∀ a : Fin 9, h256 a.val = colSize 256 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 9,
      256 / 2^a.val < 3^(h256 a.val) ∧ (h256 a.val = 0 ∨ 3^(h256 a.val-1) ≤ 256 / 2^a.val)) a)).symm
  have hg : g 256 = 9 := by decide +kernel
  have cert : ColumnLowerCertificate 9 h256 9 :=
    { potential := fun a s => (trees256 a).eval s
      initial := tree_initial_sound tree256_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree256_0 tree256_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree256_1 tree256_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree256_2 tree256_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree256_3 tree256_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree256_4 tree256_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree256_5 tree256_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree256_6 tree256_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree256_7 tree256_8 (by decide +kernel) (by decide +kernel)
      | _+8, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree256_8 (by decide +kernel) }
  apply certificate_g1 (height := h256) (w := 9) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 288 =====
namespace Erdos168G1.BaseData
def h288 : ℕ → ℕ
  | 0 => 6
  | 1 => 5
  | 2 => 4
  | 3 => 4
  | 4 => 3
  | 5 => 3
  | 6 => 2
  | 7 => 1
  | 8 => 1
  | _ => 0
def tree288_0 : PotentialTree 6 :=
  potential_tree% 6 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6"
def tree288_1 : PotentialTree 5 :=
  potential_tree% 5 "3,3,4,4,3,4,4,4,4,4,5,5,4,5,5,5,3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5"
def tree288_2 : PotentialTree 4 :=
  potential_tree% 4 "5,5,5,6,5,6,6,6,5,5,6,6,6,6,6,7"
def tree288_3 : PotentialTree 4 :=
  potential_tree% 4 "6,6,6,7,6,7,7,8,7,7,7,8,7,8,8,9"
def tree288_4 : PotentialTree 3 :=
  potential_tree% 3 "7,7,8,8,7,8,8,9"
def tree288_5 : PotentialTree 3 :=
  potential_tree% 3 "8,8,8,9,9,9,9,10"
def tree288_6 : PotentialTree 2 :=
  potential_tree% 2 "8,9,9,10"
def tree288_7 : PotentialTree 1 :=
  potential_tree% 1 "9,9"
def tree288_8 : PotentialTree 1 :=
  potential_tree% 1 "9,10"
def trees288 : (a : ℕ) → PotentialTree (h288 a)
  | 0 => tree288_0
  | 1 => tree288_1
  | 2 => tree288_2
  | 3 => tree288_3
  | 4 => tree288_4
  | 5 => tree288_5
  | 6 => tree288_6
  | 7 => tree288_7
  | 8 => tree288_8
  | _+9 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_288 : G1At 288 := by
  have hh : ∀ a : Fin 9, h288 a.val = colSize 288 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 9,
      288 / 2^a.val < 3^(h288 a.val) ∧ (h288 a.val = 0 ∨ 3^(h288 a.val-1) ≤ 288 / 2^a.val)) a)).symm
  have hg : g 288 = 9 := by decide +kernel
  have cert : ColumnLowerCertificate 9 h288 9 :=
    { potential := fun a s => (trees288 a).eval s
      initial := tree_initial_sound tree288_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree288_0 tree288_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree288_1 tree288_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree288_2 tree288_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree288_3 tree288_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree288_4 tree288_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree288_5 tree288_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree288_6 tree288_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree288_7 tree288_8 (by decide +kernel) (by decide +kernel)
      | _+8, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree288_8 (by decide +kernel) }
  apply certificate_g1 (height := h288) (w := 9) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 324 =====
namespace Erdos168G1.BaseData
def h324 : ℕ → ℕ
  | 0 => 6
  | 1 => 5
  | 2 => 5
  | 3 => 4
  | 4 => 3
  | 5 => 3
  | 6 => 2
  | 7 => 1
  | 8 => 1
  | _ => 0
def tree324_0 : PotentialTree 6 :=
  potential_tree% 6 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6"
def tree324_1 : PotentialTree 5 :=
  potential_tree% 5 "3,3,4,4,3,4,4,4,4,4,5,5,4,5,5,5,3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5"
def tree324_2 : PotentialTree 5 :=
  potential_tree% 5 "5,5,5,6,5,6,6,6,5,5,6,6,6,6,6,7,6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8"
def tree324_3 : PotentialTree 4 :=
  potential_tree% 4 "6,7,6,7,7,8,7,8,7,7,7,8,7,8,8,9"
def tree324_4 : PotentialTree 3 :=
  potential_tree% 3 "7,8,8,9,7,8,8,9"
def tree324_5 : PotentialTree 3 :=
  potential_tree% 3 "8,8,9,9,9,9,10,10"
def tree324_6 : PotentialTree 2 :=
  potential_tree% 2 "9,10,9,10"
def tree324_7 : PotentialTree 1 :=
  potential_tree% 1 "9,10"
def tree324_8 : PotentialTree 1 :=
  potential_tree% 1 "9,10"
def trees324 : (a : ℕ) → PotentialTree (h324 a)
  | 0 => tree324_0
  | 1 => tree324_1
  | 2 => tree324_2
  | 3 => tree324_3
  | 4 => tree324_4
  | 5 => tree324_5
  | 6 => tree324_6
  | 7 => tree324_7
  | 8 => tree324_8
  | _+9 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_324 : G1At 324 := by
  have hh : ∀ a : Fin 9, h324 a.val = colSize 324 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 9,
      324 / 2^a.val < 3^(h324 a.val) ∧ (h324 a.val = 0 ∨ 3^(h324 a.val-1) ≤ 324 / 2^a.val)) a)).symm
  have hg : g 324 = 9 := by decide +kernel
  have cert : ColumnLowerCertificate 9 h324 9 :=
    { potential := fun a s => (trees324 a).eval s
      initial := tree_initial_sound tree324_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree324_0 tree324_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree324_1 tree324_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree324_2 tree324_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree324_3 tree324_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree324_4 tree324_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree324_5 tree324_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree324_6 tree324_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree324_7 tree324_8 (by decide +kernel) (by decide +kernel)
      | _+8, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree324_8 (by decide +kernel) }
  apply certificate_g1 (height := h324) (w := 9) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 384 =====
namespace Erdos168G1.BaseData
def h384 : ℕ → ℕ
  | 0 => 6
  | 1 => 5
  | 2 => 5
  | 3 => 4
  | 4 => 3
  | 5 => 3
  | 6 => 2
  | 7 => 2
  | 8 => 1
  | _ => 0
def tree384_0 : PotentialTree 6 :=
  potential_tree% 6 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6"
def tree384_1 : PotentialTree 5 :=
  potential_tree% 5 "3,3,4,4,3,4,4,4,4,4,5,5,4,5,5,5,3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5"
def tree384_2 : PotentialTree 5 :=
  potential_tree% 5 "5,5,5,6,5,6,6,6,5,5,6,6,6,6,6,7,6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8"
def tree384_3 : PotentialTree 4 :=
  potential_tree% 4 "6,7,6,7,7,8,7,8,7,7,7,8,7,8,8,9"
def tree384_4 : PotentialTree 3 :=
  potential_tree% 3 "7,8,8,9,7,8,8,9"
def tree384_5 : PotentialTree 3 :=
  potential_tree% 3 "8,8,9,9,9,9,10,10"
def tree384_6 : PotentialTree 2 :=
  potential_tree% 2 "9,10,9,10"
def tree384_7 : PotentialTree 2 :=
  potential_tree% 2 "9,10,10,11"
def tree384_8 : PotentialTree 1 :=
  potential_tree% 1 "10,10"
def trees384 : (a : ℕ) → PotentialTree (h384 a)
  | 0 => tree384_0
  | 1 => tree384_1
  | 2 => tree384_2
  | 3 => tree384_3
  | 4 => tree384_4
  | 5 => tree384_5
  | 6 => tree384_6
  | 7 => tree384_7
  | 8 => tree384_8
  | _+9 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_384 : G1At 384 := by
  have hh : ∀ a : Fin 9, h384 a.val = colSize 384 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 9,
      384 / 2^a.val < 3^(h384 a.val) ∧ (h384 a.val = 0 ∨ 3^(h384 a.val-1) ≤ 384 / 2^a.val)) a)).symm
  have hg : g 384 = 10 := by decide +kernel
  have cert : ColumnLowerCertificate 9 h384 10 :=
    { potential := fun a s => (trees384 a).eval s
      initial := tree_initial_sound tree384_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree384_0 tree384_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree384_1 tree384_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree384_2 tree384_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree384_3 tree384_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree384_4 tree384_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree384_5 tree384_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree384_6 tree384_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree384_7 tree384_8 (by decide +kernel) (by decide +kernel)
      | _+8, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree384_8 (by decide +kernel) }
  apply certificate_g1 (height := h384) (w := 9) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 432 =====
namespace Erdos168G1.BaseData
def h432 : ℕ → ℕ
  | 0 => 6
  | 1 => 5
  | 2 => 5
  | 3 => 4
  | 4 => 4
  | 5 => 3
  | 6 => 2
  | 7 => 2
  | 8 => 1
  | _ => 0
def tree432_0 : PotentialTree 6 :=
  potential_tree% 6 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6"
def tree432_1 : PotentialTree 5 :=
  potential_tree% 5 "3,3,4,4,3,4,4,4,4,4,5,5,4,5,5,5,3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5"
def tree432_2 : PotentialTree 5 :=
  potential_tree% 5 "5,5,5,6,5,6,6,6,5,5,6,6,6,6,6,7,6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8"
def tree432_3 : PotentialTree 4 :=
  potential_tree% 4 "6,7,6,7,7,8,7,8,7,7,7,8,7,8,8,9"
def tree432_4 : PotentialTree 4 :=
  potential_tree% 4 "7,8,8,9,7,8,8,9,8,9,9,10,8,9,9,10"
def tree432_5 : PotentialTree 3 :=
  potential_tree% 3 "8,8,9,9,9,9,10,10"
def tree432_6 : PotentialTree 2 :=
  potential_tree% 2 "9,10,9,10"
def tree432_7 : PotentialTree 2 :=
  potential_tree% 2 "9,10,10,11"
def tree432_8 : PotentialTree 1 :=
  potential_tree% 1 "10,10"
def trees432 : (a : ℕ) → PotentialTree (h432 a)
  | 0 => tree432_0
  | 1 => tree432_1
  | 2 => tree432_2
  | 3 => tree432_3
  | 4 => tree432_4
  | 5 => tree432_5
  | 6 => tree432_6
  | 7 => tree432_7
  | 8 => tree432_8
  | _+9 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_432 : G1At 432 := by
  have hh : ∀ a : Fin 9, h432 a.val = colSize 432 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 9,
      432 / 2^a.val < 3^(h432 a.val) ∧ (h432 a.val = 0 ∨ 3^(h432 a.val-1) ≤ 432 / 2^a.val)) a)).symm
  have hg : g 432 = 10 := by decide +kernel
  have cert : ColumnLowerCertificate 9 h432 10 :=
    { potential := fun a s => (trees432 a).eval s
      initial := tree_initial_sound tree432_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree432_0 tree432_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree432_1 tree432_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree432_2 tree432_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree432_3 tree432_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree432_4 tree432_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree432_5 tree432_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree432_6 tree432_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree432_7 tree432_8 (by decide +kernel) (by decide +kernel)
      | _+8, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree432_8 (by decide +kernel) }
  apply certificate_g1 (height := h432) (w := 9) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 486 =====
namespace Erdos168G1.BaseData
def h486 : ℕ → ℕ
  | 0 => 6
  | 1 => 6
  | 2 => 5
  | 3 => 4
  | 4 => 4
  | 5 => 3
  | 6 => 2
  | 7 => 2
  | 8 => 1
  | _ => 0
def tree486_0 : PotentialTree 6 :=
  potential_tree% 6 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6"
def tree486_1 : PotentialTree 6 :=
  potential_tree% 6 "3,3,4,4,3,4,4,4,4,4,5,5,4,5,5,5,3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5,4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6"
def tree486_2 : PotentialTree 5 :=
  potential_tree% 5 "5,5,5,6,5,6,6,6,6,6,6,7,6,7,7,7,6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8"
def tree486_3 : PotentialTree 4 :=
  potential_tree% 4 "6,7,7,8,7,8,8,9,7,7,8,8,7,8,8,9"
def tree486_4 : PotentialTree 4 :=
  potential_tree% 4 "8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10"
def tree486_5 : PotentialTree 3 :=
  potential_tree% 3 "9,9,10,10,9,10,10,11"
def tree486_6 : PotentialTree 2 :=
  potential_tree% 2 "10,10,10,11"
def tree486_7 : PotentialTree 2 :=
  potential_tree% 2 "10,11,11,12"
def tree486_8 : PotentialTree 1 :=
  potential_tree% 1 "11,11"
def trees486 : (a : ℕ) → PotentialTree (h486 a)
  | 0 => tree486_0
  | 1 => tree486_1
  | 2 => tree486_2
  | 3 => tree486_3
  | 4 => tree486_4
  | 5 => tree486_5
  | 6 => tree486_6
  | 7 => tree486_7
  | 8 => tree486_8
  | _+9 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_486 : G1At 486 := by
  have hh : ∀ a : Fin 9, h486 a.val = colSize 486 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 9,
      486 / 2^a.val < 3^(h486 a.val) ∧ (h486 a.val = 0 ∨ 3^(h486 a.val-1) ≤ 486 / 2^a.val)) a)).symm
  have hg : g 486 = 11 := by decide +kernel
  have cert : ColumnLowerCertificate 9 h486 11 :=
    { potential := fun a s => (trees486 a).eval s
      initial := tree_initial_sound tree486_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree486_0 tree486_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree486_1 tree486_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree486_2 tree486_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree486_3 tree486_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree486_4 tree486_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree486_5 tree486_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree486_6 tree486_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree486_7 tree486_8 (by decide +kernel) (by decide +kernel)
      | _+8, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree486_8 (by decide +kernel) }
  apply certificate_g1 (height := h486) (w := 9) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 512 =====
namespace Erdos168G1.BaseData
def h512 : ℕ → ℕ
  | 0 => 6
  | 1 => 6
  | 2 => 5
  | 3 => 4
  | 4 => 4
  | 5 => 3
  | 6 => 2
  | 7 => 2
  | 8 => 1
  | 9 => 1
  | _ => 0
def tree512_0 : PotentialTree 6 :=
  potential_tree% 6 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6"
def tree512_1 : PotentialTree 6 :=
  potential_tree% 6 "3,3,4,4,3,4,4,4,4,4,5,5,4,5,5,5,3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5,4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6"
def tree512_2 : PotentialTree 5 :=
  potential_tree% 5 "5,5,5,6,5,6,6,6,6,6,6,7,6,7,7,7,6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8"
def tree512_3 : PotentialTree 4 :=
  potential_tree% 4 "6,7,7,8,7,8,8,9,7,7,8,8,7,8,8,9"
def tree512_4 : PotentialTree 4 :=
  potential_tree% 4 "8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10"
def tree512_5 : PotentialTree 3 :=
  potential_tree% 3 "9,9,10,10,9,10,10,11"
def tree512_6 : PotentialTree 2 :=
  potential_tree% 2 "10,10,10,11"
def tree512_7 : PotentialTree 2 :=
  potential_tree% 2 "10,11,11,12"
def tree512_8 : PotentialTree 1 :=
  potential_tree% 1 "11,11"
def tree512_9 : PotentialTree 1 :=
  potential_tree% 1 "11,12"
def trees512 : (a : ℕ) → PotentialTree (h512 a)
  | 0 => tree512_0
  | 1 => tree512_1
  | 2 => tree512_2
  | 3 => tree512_3
  | 4 => tree512_4
  | 5 => tree512_5
  | 6 => tree512_6
  | 7 => tree512_7
  | 8 => tree512_8
  | 9 => tree512_9
  | _+10 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_512 : G1At 512 := by
  have hh : ∀ a : Fin 10, h512 a.val = colSize 512 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 10,
      512 / 2^a.val < 3^(h512 a.val) ∧ (h512 a.val = 0 ∨ 3^(h512 a.val-1) ≤ 512 / 2^a.val)) a)).symm
  have hg : g 512 = 11 := by decide +kernel
  have cert : ColumnLowerCertificate 10 h512 11 :=
    { potential := fun a s => (trees512 a).eval s
      initial := tree_initial_sound tree512_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree512_0 tree512_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree512_1 tree512_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree512_2 tree512_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree512_3 tree512_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree512_4 tree512_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree512_5 tree512_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree512_6 tree512_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree512_7 tree512_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree512_8 tree512_9 (by decide +kernel) (by decide +kernel)
      | _+9, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree512_9 (by decide +kernel) }
  apply certificate_g1 (height := h512) (w := 10) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 576 =====
namespace Erdos168G1.BaseData
def h576 : ℕ → ℕ
  | 0 => 6
  | 1 => 6
  | 2 => 5
  | 3 => 4
  | 4 => 4
  | 5 => 3
  | 6 => 3
  | 7 => 2
  | 8 => 1
  | 9 => 1
  | _ => 0
def tree576_0 : PotentialTree 6 :=
  potential_tree% 6 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6"
def tree576_1 : PotentialTree 6 :=
  potential_tree% 6 "3,3,4,4,3,4,4,4,4,4,5,5,4,5,5,5,3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5,4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6"
def tree576_2 : PotentialTree 5 :=
  potential_tree% 5 "5,5,5,6,5,6,6,6,6,6,6,7,6,7,7,7,6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8"
def tree576_3 : PotentialTree 4 :=
  potential_tree% 4 "6,7,7,8,7,8,8,9,7,7,8,8,7,8,8,9"
def tree576_4 : PotentialTree 4 :=
  potential_tree% 4 "8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10"
def tree576_5 : PotentialTree 3 :=
  potential_tree% 3 "9,9,10,10,9,10,10,11"
def tree576_6 : PotentialTree 3 :=
  potential_tree% 3 "10,10,10,11,11,11,11,12"
def tree576_7 : PotentialTree 2 :=
  potential_tree% 2 "10,11,11,12"
def tree576_8 : PotentialTree 1 :=
  potential_tree% 1 "11,11"
def tree576_9 : PotentialTree 1 :=
  potential_tree% 1 "11,12"
def trees576 : (a : ℕ) → PotentialTree (h576 a)
  | 0 => tree576_0
  | 1 => tree576_1
  | 2 => tree576_2
  | 3 => tree576_3
  | 4 => tree576_4
  | 5 => tree576_5
  | 6 => tree576_6
  | 7 => tree576_7
  | 8 => tree576_8
  | 9 => tree576_9
  | _+10 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_576 : G1At 576 := by
  have hh : ∀ a : Fin 10, h576 a.val = colSize 576 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 10,
      576 / 2^a.val < 3^(h576 a.val) ∧ (h576 a.val = 0 ∨ 3^(h576 a.val-1) ≤ 576 / 2^a.val)) a)).symm
  have hg : g 576 = 11 := by decide +kernel
  have cert : ColumnLowerCertificate 10 h576 11 :=
    { potential := fun a s => (trees576 a).eval s
      initial := tree_initial_sound tree576_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree576_0 tree576_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree576_1 tree576_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree576_2 tree576_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree576_3 tree576_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree576_4 tree576_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree576_5 tree576_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree576_6 tree576_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree576_7 tree576_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree576_8 tree576_9 (by decide +kernel) (by decide +kernel)
      | _+9, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree576_9 (by decide +kernel) }
  apply certificate_g1 (height := h576) (w := 10) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 648 =====
namespace Erdos168G1.BaseData
def h648 : ℕ → ℕ
  | 0 => 6
  | 1 => 6
  | 2 => 5
  | 3 => 5
  | 4 => 4
  | 5 => 3
  | 6 => 3
  | 7 => 2
  | 8 => 1
  | 9 => 1
  | _ => 0
def tree648_0 : PotentialTree 6 :=
  potential_tree% 6 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6"
def tree648_1 : PotentialTree 6 :=
  potential_tree% 6 "3,3,4,4,3,4,4,4,4,4,5,5,4,5,5,5,3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5,4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6"
def tree648_2 : PotentialTree 5 :=
  potential_tree% 5 "5,5,5,6,5,6,6,6,6,6,6,7,6,7,7,7,6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8"
def tree648_3 : PotentialTree 5 :=
  potential_tree% 5 "6,7,7,8,7,8,8,9,7,7,8,8,7,8,8,9,7,8,8,9,8,9,9,10,8,8,9,9,8,9,9,10"
def tree648_4 : PotentialTree 4 :=
  potential_tree% 4 "8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10"
def tree648_5 : PotentialTree 3 :=
  potential_tree% 3 "9,10,10,11,9,10,10,11"
def tree648_6 : PotentialTree 3 :=
  potential_tree% 3 "10,10,11,11,11,11,12,12"
def tree648_7 : PotentialTree 2 :=
  potential_tree% 2 "11,12,11,12"
def tree648_8 : PotentialTree 1 :=
  potential_tree% 1 "11,12"
def tree648_9 : PotentialTree 1 :=
  potential_tree% 1 "11,12"
def trees648 : (a : ℕ) → PotentialTree (h648 a)
  | 0 => tree648_0
  | 1 => tree648_1
  | 2 => tree648_2
  | 3 => tree648_3
  | 4 => tree648_4
  | 5 => tree648_5
  | 6 => tree648_6
  | 7 => tree648_7
  | 8 => tree648_8
  | 9 => tree648_9
  | _+10 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_648 : G1At 648 := by
  have hh : ∀ a : Fin 10, h648 a.val = colSize 648 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 10,
      648 / 2^a.val < 3^(h648 a.val) ∧ (h648 a.val = 0 ∨ 3^(h648 a.val-1) ≤ 648 / 2^a.val)) a)).symm
  have hg : g 648 = 11 := by decide +kernel
  have cert : ColumnLowerCertificate 10 h648 11 :=
    { potential := fun a s => (trees648 a).eval s
      initial := tree_initial_sound tree648_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree648_0 tree648_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree648_1 tree648_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree648_2 tree648_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree648_3 tree648_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree648_4 tree648_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree648_5 tree648_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree648_6 tree648_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree648_7 tree648_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree648_8 tree648_9 (by decide +kernel) (by decide +kernel)
      | _+9, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree648_9 (by decide +kernel) }
  apply certificate_g1 (height := h648) (w := 10) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 729 =====
namespace Erdos168G1.BaseData
def h729 : ℕ → ℕ
  | 0 => 7
  | 1 => 6
  | 2 => 5
  | 3 => 5
  | 4 => 4
  | 5 => 3
  | 6 => 3
  | 7 => 2
  | 8 => 1
  | 9 => 1
  | _ => 0
def tree729_0 : PotentialTree 7 :=
  potential_tree% 7 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7"
def tree729_1 : PotentialTree 6 :=
  potential_tree% 6 "3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6"
def tree729_2 : PotentialTree 5 :=
  potential_tree% 5 "6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8,6,6,6,7,7,7,7,8,7,7,7,8,7,8,8,8"
def tree729_3 : PotentialTree 5 :=
  potential_tree% 5 "7,8,7,8,7,8,8,9,8,8,8,9,8,9,9,10,8,9,8,9,8,9,9,10,9,9,9,10,9,10,10,11"
def tree729_4 : PotentialTree 4 :=
  potential_tree% 4 "8,9,9,10,9,10,10,11,9,9,10,10,9,10,10,11"
def tree729_5 : PotentialTree 3 :=
  potential_tree% 3 "10,10,10,11,10,11,11,11"
def tree729_6 : PotentialTree 3 :=
  potential_tree% 3 "10,11,11,12,11,12,12,13"
def tree729_7 : PotentialTree 2 :=
  potential_tree% 2 "11,12,12,12"
def tree729_8 : PotentialTree 1 :=
  potential_tree% 1 "12,12"
def tree729_9 : PotentialTree 1 :=
  potential_tree% 1 "12,13"
def trees729 : (a : ℕ) → PotentialTree (h729 a)
  | 0 => tree729_0
  | 1 => tree729_1
  | 2 => tree729_2
  | 3 => tree729_3
  | 4 => tree729_4
  | 5 => tree729_5
  | 6 => tree729_6
  | 7 => tree729_7
  | 8 => tree729_8
  | 9 => tree729_9
  | _+10 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_729 : G1At 729 := by
  have hh : ∀ a : Fin 10, h729 a.val = colSize 729 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 10,
      729 / 2^a.val < 3^(h729 a.val) ∧ (h729 a.val = 0 ∨ 3^(h729 a.val-1) ≤ 729 / 2^a.val)) a)).symm
  have hg : g 729 = 12 := by decide +kernel
  have cert : ColumnLowerCertificate 10 h729 12 :=
    { potential := fun a s => (trees729 a).eval s
      initial := tree_initial_sound tree729_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree729_0 tree729_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree729_1 tree729_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree729_2 tree729_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree729_3 tree729_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree729_4 tree729_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree729_5 tree729_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree729_6 tree729_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree729_7 tree729_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree729_8 tree729_9 (by decide +kernel) (by decide +kernel)
      | _+9, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree729_9 (by decide +kernel) }
  apply certificate_g1 (height := h729) (w := 10) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 768 =====
namespace Erdos168G1.BaseData
def h768 : ℕ → ℕ
  | 0 => 7
  | 1 => 6
  | 2 => 5
  | 3 => 5
  | 4 => 4
  | 5 => 3
  | 6 => 3
  | 7 => 2
  | 8 => 2
  | 9 => 1
  | _ => 0
def tree768_0 : PotentialTree 7 :=
  potential_tree% 7 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7"
def tree768_1 : PotentialTree 6 :=
  potential_tree% 6 "3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6"
def tree768_2 : PotentialTree 5 :=
  potential_tree% 5 "6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8,6,6,6,7,7,7,7,8,7,7,7,8,7,8,8,8"
def tree768_3 : PotentialTree 5 :=
  potential_tree% 5 "7,8,7,8,7,8,8,9,8,8,8,9,8,9,9,10,8,9,8,9,8,9,9,10,9,9,9,10,9,10,10,11"
def tree768_4 : PotentialTree 4 :=
  potential_tree% 4 "8,9,9,10,9,10,10,11,9,9,10,10,9,10,10,11"
def tree768_5 : PotentialTree 3 :=
  potential_tree% 3 "10,10,10,11,10,11,11,11"
def tree768_6 : PotentialTree 3 :=
  potential_tree% 3 "10,11,11,12,11,12,12,13"
def tree768_7 : PotentialTree 2 :=
  potential_tree% 2 "11,12,12,12"
def tree768_8 : PotentialTree 2 :=
  potential_tree% 2 "12,12,13,13"
def tree768_9 : PotentialTree 1 :=
  potential_tree% 1 "12,13"
def trees768 : (a : ℕ) → PotentialTree (h768 a)
  | 0 => tree768_0
  | 1 => tree768_1
  | 2 => tree768_2
  | 3 => tree768_3
  | 4 => tree768_4
  | 5 => tree768_5
  | 6 => tree768_6
  | 7 => tree768_7
  | 8 => tree768_8
  | 9 => tree768_9
  | _+10 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_768 : G1At 768 := by
  have hh : ∀ a : Fin 10, h768 a.val = colSize 768 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 10,
      768 / 2^a.val < 3^(h768 a.val) ∧ (h768 a.val = 0 ∨ 3^(h768 a.val-1) ≤ 768 / 2^a.val)) a)).symm
  have hg : g 768 = 12 := by decide +kernel
  have cert : ColumnLowerCertificate 10 h768 12 :=
    { potential := fun a s => (trees768 a).eval s
      initial := tree_initial_sound tree768_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree768_0 tree768_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree768_1 tree768_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree768_2 tree768_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree768_3 tree768_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree768_4 tree768_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree768_5 tree768_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree768_6 tree768_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree768_7 tree768_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree768_8 tree768_9 (by decide +kernel) (by decide +kernel)
      | _+9, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree768_9 (by decide +kernel) }
  apply certificate_g1 (height := h768) (w := 10) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 864 =====
namespace Erdos168G1.BaseData
def h864 : ℕ → ℕ
  | 0 => 7
  | 1 => 6
  | 2 => 5
  | 3 => 5
  | 4 => 4
  | 5 => 4
  | 6 => 3
  | 7 => 2
  | 8 => 2
  | 9 => 1
  | _ => 0
def tree864_0 : PotentialTree 7 :=
  potential_tree% 7 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7"
def tree864_1 : PotentialTree 6 :=
  potential_tree% 6 "3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6"
def tree864_2 : PotentialTree 5 :=
  potential_tree% 5 "6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8,6,6,6,7,7,7,7,8,7,7,7,8,7,8,8,8"
def tree864_3 : PotentialTree 5 :=
  potential_tree% 5 "7,8,7,8,7,8,8,9,8,8,8,9,8,9,9,10,8,9,8,9,8,9,9,10,9,9,9,10,9,10,10,11"
def tree864_4 : PotentialTree 4 :=
  potential_tree% 4 "8,9,9,10,9,10,10,11,9,9,10,10,9,10,10,11"
def tree864_5 : PotentialTree 4 :=
  potential_tree% 4 "10,10,10,11,10,11,11,11,11,11,11,12,11,12,12,12"
def tree864_6 : PotentialTree 3 :=
  potential_tree% 3 "11,11,12,12,11,12,12,13"
def tree864_7 : PotentialTree 2 :=
  potential_tree% 2 "12,12,12,13"
def tree864_8 : PotentialTree 2 :=
  potential_tree% 2 "12,13,13,14"
def tree864_9 : PotentialTree 1 :=
  potential_tree% 1 "13,13"
def trees864 : (a : ℕ) → PotentialTree (h864 a)
  | 0 => tree864_0
  | 1 => tree864_1
  | 2 => tree864_2
  | 3 => tree864_3
  | 4 => tree864_4
  | 5 => tree864_5
  | 6 => tree864_6
  | 7 => tree864_7
  | 8 => tree864_8
  | 9 => tree864_9
  | _+10 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_864 : G1At 864 := by
  have hh : ∀ a : Fin 10, h864 a.val = colSize 864 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 10,
      864 / 2^a.val < 3^(h864 a.val) ∧ (h864 a.val = 0 ∨ 3^(h864 a.val-1) ≤ 864 / 2^a.val)) a)).symm
  have hg : g 864 = 13 := by decide +kernel
  have cert : ColumnLowerCertificate 10 h864 13 :=
    { potential := fun a s => (trees864 a).eval s
      initial := tree_initial_sound tree864_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree864_0 tree864_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree864_1 tree864_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree864_2 tree864_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree864_3 tree864_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree864_4 tree864_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree864_5 tree864_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree864_6 tree864_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree864_7 tree864_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree864_8 tree864_9 (by decide +kernel) (by decide +kernel)
      | _+9, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree864_9 (by decide +kernel) }
  apply certificate_g1 (height := h864) (w := 10) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 972 =====
namespace Erdos168G1.BaseData
def h972 : ℕ → ℕ
  | 0 => 7
  | 1 => 6
  | 2 => 6
  | 3 => 5
  | 4 => 4
  | 5 => 4
  | 6 => 3
  | 7 => 2
  | 8 => 2
  | 9 => 1
  | _ => 0
def tree972_0 : PotentialTree 7 :=
  potential_tree% 7 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7"
def tree972_1 : PotentialTree 6 :=
  potential_tree% 6 "3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6"
def tree972_2 : PotentialTree 6 :=
  potential_tree% 6 "6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8,6,6,6,7,7,7,7,8,7,7,7,8,7,8,8,8,7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9"
def tree972_3 : PotentialTree 5 :=
  potential_tree% 5 "7,8,8,9,7,8,8,9,8,9,9,10,8,9,9,10,8,9,8,9,8,9,9,10,9,9,9,10,9,10,10,11"
def tree972_4 : PotentialTree 4 :=
  potential_tree% 4 "9,9,10,10,9,10,10,11,9,9,10,10,10,10,11,11"
def tree972_5 : PotentialTree 4 :=
  potential_tree% 4 "10,10,10,11,11,11,11,12,11,11,11,12,12,12,12,13"
def tree972_6 : PotentialTree 3 :=
  potential_tree% 3 "11,12,12,13,11,12,12,13"
def tree972_7 : PotentialTree 2 :=
  potential_tree% 2 "12,12,13,13"
def tree972_8 : PotentialTree 2 :=
  potential_tree% 2 "12,13,13,14"
def tree972_9 : PotentialTree 1 :=
  potential_tree% 1 "13,13"
def trees972 : (a : ℕ) → PotentialTree (h972 a)
  | 0 => tree972_0
  | 1 => tree972_1
  | 2 => tree972_2
  | 3 => tree972_3
  | 4 => tree972_4
  | 5 => tree972_5
  | 6 => tree972_6
  | 7 => tree972_7
  | 8 => tree972_8
  | 9 => tree972_9
  | _+10 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_972 : G1At 972 := by
  have hh : ∀ a : Fin 10, h972 a.val = colSize 972 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 10,
      972 / 2^a.val < 3^(h972 a.val) ∧ (h972 a.val = 0 ∨ 3^(h972 a.val-1) ≤ 972 / 2^a.val)) a)).symm
  have hg : g 972 = 13 := by decide +kernel
  have cert : ColumnLowerCertificate 10 h972 13 :=
    { potential := fun a s => (trees972 a).eval s
      initial := tree_initial_sound tree972_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree972_0 tree972_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree972_1 tree972_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree972_2 tree972_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree972_3 tree972_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree972_4 tree972_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree972_5 tree972_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree972_6 tree972_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree972_7 tree972_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree972_8 tree972_9 (by decide +kernel) (by decide +kernel)
      | _+9, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree972_9 (by decide +kernel) }
  apply certificate_g1 (height := h972) (w := 10) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 1024 =====
namespace Erdos168G1.BaseData
def h1024 : ℕ → ℕ
  | 0 => 7
  | 1 => 6
  | 2 => 6
  | 3 => 5
  | 4 => 4
  | 5 => 4
  | 6 => 3
  | 7 => 2
  | 8 => 2
  | 9 => 1
  | 10 => 1
  | _ => 0
def tree1024_0 : PotentialTree 7 :=
  potential_tree% 7 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7"
def tree1024_1 : PotentialTree 6 :=
  potential_tree% 6 "3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6"
def tree1024_2 : PotentialTree 6 :=
  potential_tree% 6 "6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8,6,6,6,7,7,7,7,8,7,7,7,8,7,8,8,8,7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9"
def tree1024_3 : PotentialTree 5 :=
  potential_tree% 5 "7,8,8,9,7,8,8,9,8,9,9,10,8,9,9,10,8,9,8,9,8,9,9,10,9,9,9,10,9,10,10,11"
def tree1024_4 : PotentialTree 4 :=
  potential_tree% 4 "9,9,10,10,9,10,10,11,9,9,10,10,10,10,11,11"
def tree1024_5 : PotentialTree 4 :=
  potential_tree% 4 "10,10,10,11,11,11,11,12,11,11,11,12,12,12,12,13"
def tree1024_6 : PotentialTree 3 :=
  potential_tree% 3 "11,12,12,13,11,12,12,13"
def tree1024_7 : PotentialTree 2 :=
  potential_tree% 2 "12,12,13,13"
def tree1024_8 : PotentialTree 2 :=
  potential_tree% 2 "12,13,13,14"
def tree1024_9 : PotentialTree 1 :=
  potential_tree% 1 "13,13"
def tree1024_10 : PotentialTree 1 :=
  potential_tree% 1 "13,14"
def trees1024 : (a : ℕ) → PotentialTree (h1024 a)
  | 0 => tree1024_0
  | 1 => tree1024_1
  | 2 => tree1024_2
  | 3 => tree1024_3
  | 4 => tree1024_4
  | 5 => tree1024_5
  | 6 => tree1024_6
  | 7 => tree1024_7
  | 8 => tree1024_8
  | 9 => tree1024_9
  | 10 => tree1024_10
  | _+11 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_1024 : G1At 1024 := by
  have hh : ∀ a : Fin 11, h1024 a.val = colSize 1024 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 11,
      1024 / 2^a.val < 3^(h1024 a.val) ∧ (h1024 a.val = 0 ∨ 3^(h1024 a.val-1) ≤ 1024 / 2^a.val)) a)).symm
  have hg : g 1024 = 13 := by decide +kernel
  have cert : ColumnLowerCertificate 11 h1024 13 :=
    { potential := fun a s => (trees1024 a).eval s
      initial := tree_initial_sound tree1024_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree1024_0 tree1024_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree1024_1 tree1024_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree1024_2 tree1024_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree1024_3 tree1024_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree1024_4 tree1024_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree1024_5 tree1024_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree1024_6 tree1024_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree1024_7 tree1024_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree1024_8 tree1024_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree1024_9 tree1024_10 (by decide +kernel) (by decide +kernel)
      | _+10, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree1024_10 (by decide +kernel) }
  apply certificate_g1 (height := h1024) (w := 11) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 1152 =====
namespace Erdos168G1.BaseData
def h1152 : ℕ → ℕ
  | 0 => 7
  | 1 => 6
  | 2 => 6
  | 3 => 5
  | 4 => 4
  | 5 => 4
  | 6 => 3
  | 7 => 3
  | 8 => 2
  | 9 => 1
  | 10 => 1
  | _ => 0
def tree1152_0 : PotentialTree 7 :=
  potential_tree% 7 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7"
def tree1152_1 : PotentialTree 6 :=
  potential_tree% 6 "3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6"
def tree1152_2 : PotentialTree 6 :=
  potential_tree% 6 "6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8,6,6,6,7,7,7,7,8,7,7,7,8,7,8,8,8,7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9"
def tree1152_3 : PotentialTree 5 :=
  potential_tree% 5 "7,8,8,9,7,8,8,9,8,9,9,10,8,9,9,10,8,9,8,9,8,9,9,10,9,9,9,10,9,10,10,11"
def tree1152_4 : PotentialTree 4 :=
  potential_tree% 4 "9,9,10,10,9,10,10,11,9,9,10,10,10,10,11,11"
def tree1152_5 : PotentialTree 4 :=
  potential_tree% 4 "10,10,10,11,11,11,11,12,11,11,11,12,12,12,12,13"
def tree1152_6 : PotentialTree 3 :=
  potential_tree% 3 "11,12,12,13,11,12,12,13"
def tree1152_7 : PotentialTree 3 :=
  potential_tree% 3 "12,12,13,13,13,13,14,14"
def tree1152_8 : PotentialTree 2 :=
  potential_tree% 2 "13,14,13,14"
def tree1152_9 : PotentialTree 1 :=
  potential_tree% 1 "13,14"
def tree1152_10 : PotentialTree 1 :=
  potential_tree% 1 "13,14"
def trees1152 : (a : ℕ) → PotentialTree (h1152 a)
  | 0 => tree1152_0
  | 1 => tree1152_1
  | 2 => tree1152_2
  | 3 => tree1152_3
  | 4 => tree1152_4
  | 5 => tree1152_5
  | 6 => tree1152_6
  | 7 => tree1152_7
  | 8 => tree1152_8
  | 9 => tree1152_9
  | 10 => tree1152_10
  | _+11 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_1152 : G1At 1152 := by
  have hh : ∀ a : Fin 11, h1152 a.val = colSize 1152 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 11,
      1152 / 2^a.val < 3^(h1152 a.val) ∧ (h1152 a.val = 0 ∨ 3^(h1152 a.val-1) ≤ 1152 / 2^a.val)) a)).symm
  have hg : g 1152 = 13 := by decide +kernel
  have cert : ColumnLowerCertificate 11 h1152 13 :=
    { potential := fun a s => (trees1152 a).eval s
      initial := tree_initial_sound tree1152_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree1152_0 tree1152_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree1152_1 tree1152_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree1152_2 tree1152_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree1152_3 tree1152_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree1152_4 tree1152_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree1152_5 tree1152_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree1152_6 tree1152_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree1152_7 tree1152_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree1152_8 tree1152_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree1152_9 tree1152_10 (by decide +kernel) (by decide +kernel)
      | _+10, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree1152_10 (by decide +kernel) }
  apply certificate_g1 (height := h1152) (w := 11) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 1296 =====
namespace Erdos168G1.BaseData
def h1296 : ℕ → ℕ
  | 0 => 7
  | 1 => 6
  | 2 => 6
  | 3 => 5
  | 4 => 5
  | 5 => 4
  | 6 => 3
  | 7 => 3
  | 8 => 2
  | 9 => 1
  | 10 => 1
  | _ => 0
def tree1296_0 : PotentialTree 7 :=
  potential_tree% 7 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7"
def tree1296_1 : PotentialTree 6 :=
  potential_tree% 6 "3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6"
def tree1296_2 : PotentialTree 6 :=
  potential_tree% 6 "6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8,6,6,6,7,7,7,7,8,7,7,7,8,7,8,8,8,7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9"
def tree1296_3 : PotentialTree 5 :=
  potential_tree% 5 "7,8,8,9,7,8,8,9,8,9,9,10,8,9,9,10,8,9,8,9,8,9,9,10,9,9,9,10,9,10,10,11"
def tree1296_4 : PotentialTree 5 :=
  potential_tree% 5 "9,9,10,10,9,10,10,11,9,9,10,10,10,10,11,11,10,10,11,11,10,11,11,12,10,10,11,11,11,11,12,12"
def tree1296_5 : PotentialTree 4 :=
  potential_tree% 4 "10,11,10,11,11,12,11,12,11,11,11,12,12,12,12,13"
def tree1296_6 : PotentialTree 3 :=
  potential_tree% 3 "11,12,12,13,11,12,12,13"
def tree1296_7 : PotentialTree 3 :=
  potential_tree% 3 "12,12,13,13,13,13,14,14"
def tree1296_8 : PotentialTree 2 :=
  potential_tree% 2 "13,14,13,14"
def tree1296_9 : PotentialTree 1 :=
  potential_tree% 1 "13,14"
def tree1296_10 : PotentialTree 1 :=
  potential_tree% 1 "13,14"
def trees1296 : (a : ℕ) → PotentialTree (h1296 a)
  | 0 => tree1296_0
  | 1 => tree1296_1
  | 2 => tree1296_2
  | 3 => tree1296_3
  | 4 => tree1296_4
  | 5 => tree1296_5
  | 6 => tree1296_6
  | 7 => tree1296_7
  | 8 => tree1296_8
  | 9 => tree1296_9
  | 10 => tree1296_10
  | _+11 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_1296 : G1At 1296 := by
  have hh : ∀ a : Fin 11, h1296 a.val = colSize 1296 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 11,
      1296 / 2^a.val < 3^(h1296 a.val) ∧ (h1296 a.val = 0 ∨ 3^(h1296 a.val-1) ≤ 1296 / 2^a.val)) a)).symm
  have hg : g 1296 = 13 := by decide +kernel
  have cert : ColumnLowerCertificate 11 h1296 13 :=
    { potential := fun a s => (trees1296 a).eval s
      initial := tree_initial_sound tree1296_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree1296_0 tree1296_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree1296_1 tree1296_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree1296_2 tree1296_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree1296_3 tree1296_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree1296_4 tree1296_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree1296_5 tree1296_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree1296_6 tree1296_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree1296_7 tree1296_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree1296_8 tree1296_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree1296_9 tree1296_10 (by decide +kernel) (by decide +kernel)
      | _+10, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree1296_10 (by decide +kernel) }
  apply certificate_g1 (height := h1296) (w := 11) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 1458 =====
namespace Erdos168G1.BaseData
def h1458 : ℕ → ℕ
  | 0 => 7
  | 1 => 7
  | 2 => 6
  | 3 => 5
  | 4 => 5
  | 5 => 4
  | 6 => 3
  | 7 => 3
  | 8 => 2
  | 9 => 1
  | 10 => 1
  | _ => 0
def tree1458_0 : PotentialTree 7 :=
  potential_tree% 7 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7"
def tree1458_1 : PotentialTree 7 :=
  potential_tree% 7 "3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7"
def tree1458_2 : PotentialTree 6 :=
  potential_tree% 6 "6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8,7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9"
def tree1458_3 : PotentialTree 5 :=
  potential_tree% 5 "8,8,8,9,8,9,9,10,9,9,9,10,9,10,10,11,8,9,8,9,9,10,9,10,9,9,9,10,9,10,10,11"
def tree1458_4 : PotentialTree 5 :=
  potential_tree% 5 "9,10,10,11,9,10,10,11,10,10,11,11,10,11,11,12,10,11,11,12,10,11,11,12,11,11,12,12,11,12,12,13"
def tree1458_5 : PotentialTree 4 :=
  potential_tree% 4 "11,11,11,12,12,12,12,13,11,11,12,12,12,12,13,13"
def tree1458_6 : PotentialTree 3 :=
  potential_tree% 3 "12,13,12,13,12,13,13,14"
def tree1458_7 : PotentialTree 3 :=
  potential_tree% 3 "12,13,13,14,13,14,14,15"
def tree1458_8 : PotentialTree 2 :=
  potential_tree% 2 "13,14,14,14"
def tree1458_9 : PotentialTree 1 :=
  potential_tree% 1 "14,14"
def tree1458_10 : PotentialTree 1 :=
  potential_tree% 1 "14,15"
def trees1458 : (a : ℕ) → PotentialTree (h1458 a)
  | 0 => tree1458_0
  | 1 => tree1458_1
  | 2 => tree1458_2
  | 3 => tree1458_3
  | 4 => tree1458_4
  | 5 => tree1458_5
  | 6 => tree1458_6
  | 7 => tree1458_7
  | 8 => tree1458_8
  | 9 => tree1458_9
  | 10 => tree1458_10
  | _+11 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_1458 : G1At 1458 := by
  have hh : ∀ a : Fin 11, h1458 a.val = colSize 1458 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 11,
      1458 / 2^a.val < 3^(h1458 a.val) ∧ (h1458 a.val = 0 ∨ 3^(h1458 a.val-1) ≤ 1458 / 2^a.val)) a)).symm
  have hg : g 1458 = 14 := by decide +kernel
  have cert : ColumnLowerCertificate 11 h1458 14 :=
    { potential := fun a s => (trees1458 a).eval s
      initial := tree_initial_sound tree1458_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree1458_0 tree1458_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree1458_1 tree1458_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree1458_2 tree1458_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree1458_3 tree1458_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree1458_4 tree1458_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree1458_5 tree1458_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree1458_6 tree1458_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree1458_7 tree1458_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree1458_8 tree1458_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree1458_9 tree1458_10 (by decide +kernel) (by decide +kernel)
      | _+10, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree1458_10 (by decide +kernel) }
  apply certificate_g1 (height := h1458) (w := 11) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 1536 =====
namespace Erdos168G1.BaseData
def h1536 : ℕ → ℕ
  | 0 => 7
  | 1 => 7
  | 2 => 6
  | 3 => 5
  | 4 => 5
  | 5 => 4
  | 6 => 3
  | 7 => 3
  | 8 => 2
  | 9 => 2
  | 10 => 1
  | _ => 0
def tree1536_0 : PotentialTree 7 :=
  potential_tree% 7 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7"
def tree1536_1 : PotentialTree 7 :=
  potential_tree% 7 "3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7"
def tree1536_2 : PotentialTree 6 :=
  potential_tree% 6 "6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8,7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9"
def tree1536_3 : PotentialTree 5 :=
  potential_tree% 5 "8,8,8,9,8,9,9,10,9,9,9,10,9,10,10,11,8,9,8,9,9,10,9,10,9,9,9,10,9,10,10,11"
def tree1536_4 : PotentialTree 5 :=
  potential_tree% 5 "9,10,10,11,9,10,10,11,10,10,11,11,10,11,11,12,10,11,11,12,10,11,11,12,11,11,12,12,11,12,12,13"
def tree1536_5 : PotentialTree 4 :=
  potential_tree% 4 "11,11,11,12,12,12,12,13,11,11,12,12,12,12,13,13"
def tree1536_6 : PotentialTree 3 :=
  potential_tree% 3 "12,13,12,13,12,13,13,14"
def tree1536_7 : PotentialTree 3 :=
  potential_tree% 3 "12,13,13,14,13,14,14,15"
def tree1536_8 : PotentialTree 2 :=
  potential_tree% 2 "13,14,14,14"
def tree1536_9 : PotentialTree 2 :=
  potential_tree% 2 "14,14,15,15"
def tree1536_10 : PotentialTree 1 :=
  potential_tree% 1 "14,15"
def trees1536 : (a : ℕ) → PotentialTree (h1536 a)
  | 0 => tree1536_0
  | 1 => tree1536_1
  | 2 => tree1536_2
  | 3 => tree1536_3
  | 4 => tree1536_4
  | 5 => tree1536_5
  | 6 => tree1536_6
  | 7 => tree1536_7
  | 8 => tree1536_8
  | 9 => tree1536_9
  | 10 => tree1536_10
  | _+11 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_1536 : G1At 1536 := by
  have hh : ∀ a : Fin 11, h1536 a.val = colSize 1536 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 11,
      1536 / 2^a.val < 3^(h1536 a.val) ∧ (h1536 a.val = 0 ∨ 3^(h1536 a.val-1) ≤ 1536 / 2^a.val)) a)).symm
  have hg : g 1536 = 14 := by decide +kernel
  have cert : ColumnLowerCertificate 11 h1536 14 :=
    { potential := fun a s => (trees1536 a).eval s
      initial := tree_initial_sound tree1536_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree1536_0 tree1536_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree1536_1 tree1536_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree1536_2 tree1536_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree1536_3 tree1536_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree1536_4 tree1536_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree1536_5 tree1536_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree1536_6 tree1536_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree1536_7 tree1536_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree1536_8 tree1536_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree1536_9 tree1536_10 (by decide +kernel) (by decide +kernel)
      | _+10, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree1536_10 (by decide +kernel) }
  apply certificate_g1 (height := h1536) (w := 11) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 1728 =====
namespace Erdos168G1.BaseData
def h1728 : ℕ → ℕ
  | 0 => 7
  | 1 => 7
  | 2 => 6
  | 3 => 5
  | 4 => 5
  | 5 => 4
  | 6 => 4
  | 7 => 3
  | 8 => 2
  | 9 => 2
  | 10 => 1
  | _ => 0
def tree1728_0 : PotentialTree 7 :=
  potential_tree% 7 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7"
def tree1728_1 : PotentialTree 7 :=
  potential_tree% 7 "3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7"
def tree1728_2 : PotentialTree 6 :=
  potential_tree% 6 "6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8,7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9"
def tree1728_3 : PotentialTree 5 :=
  potential_tree% 5 "8,8,8,9,8,9,9,10,9,9,9,10,9,10,10,11,8,9,8,9,9,10,9,10,9,9,9,10,9,10,10,11"
def tree1728_4 : PotentialTree 5 :=
  potential_tree% 5 "9,10,10,11,9,10,10,11,10,10,11,11,10,11,11,12,10,11,11,12,10,11,11,12,11,11,12,12,11,12,12,13"
def tree1728_5 : PotentialTree 4 :=
  potential_tree% 4 "11,11,11,12,12,12,12,13,11,11,12,12,12,12,13,13"
def tree1728_6 : PotentialTree 4 :=
  potential_tree% 4 "12,13,12,13,12,13,13,14,13,14,13,14,13,14,14,15"
def tree1728_7 : PotentialTree 3 :=
  potential_tree% 3 "13,13,14,14,13,14,14,15"
def tree1728_8 : PotentialTree 2 :=
  potential_tree% 2 "14,14,14,15"
def tree1728_9 : PotentialTree 2 :=
  potential_tree% 2 "14,15,15,16"
def tree1728_10 : PotentialTree 1 :=
  potential_tree% 1 "15,15"
def trees1728 : (a : ℕ) → PotentialTree (h1728 a)
  | 0 => tree1728_0
  | 1 => tree1728_1
  | 2 => tree1728_2
  | 3 => tree1728_3
  | 4 => tree1728_4
  | 5 => tree1728_5
  | 6 => tree1728_6
  | 7 => tree1728_7
  | 8 => tree1728_8
  | 9 => tree1728_9
  | 10 => tree1728_10
  | _+11 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_1728 : G1At 1728 := by
  have hh : ∀ a : Fin 11, h1728 a.val = colSize 1728 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 11,
      1728 / 2^a.val < 3^(h1728 a.val) ∧ (h1728 a.val = 0 ∨ 3^(h1728 a.val-1) ≤ 1728 / 2^a.val)) a)).symm
  have hg : g 1728 = 15 := by decide +kernel
  have cert : ColumnLowerCertificate 11 h1728 15 :=
    { potential := fun a s => (trees1728 a).eval s
      initial := tree_initial_sound tree1728_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree1728_0 tree1728_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree1728_1 tree1728_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree1728_2 tree1728_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree1728_3 tree1728_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree1728_4 tree1728_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree1728_5 tree1728_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree1728_6 tree1728_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree1728_7 tree1728_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree1728_8 tree1728_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree1728_9 tree1728_10 (by decide +kernel) (by decide +kernel)
      | _+10, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree1728_10 (by decide +kernel) }
  apply certificate_g1 (height := h1728) (w := 11) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 1944 =====
namespace Erdos168G1.BaseData
def h1944 : ℕ → ℕ
  | 0 => 7
  | 1 => 7
  | 2 => 6
  | 3 => 6
  | 4 => 5
  | 5 => 4
  | 6 => 4
  | 7 => 3
  | 8 => 2
  | 9 => 2
  | 10 => 1
  | _ => 0
def tree1944_0 : PotentialTree 7 :=
  potential_tree% 7 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7"
def tree1944_1 : PotentialTree 7 :=
  potential_tree% 7 "3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7"
def tree1944_2 : PotentialTree 6 :=
  potential_tree% 6 "6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8,7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9"
def tree1944_3 : PotentialTree 6 :=
  potential_tree% 6 "8,8,8,9,8,9,9,10,9,9,9,10,9,10,10,11,8,9,8,9,9,10,9,10,9,9,9,10,9,10,10,11,9,9,9,10,9,10,10,11,10,10,10,11,10,11,11,12,9,10,9,10,10,11,10,11,10,10,10,11,10,11,11,12"
def tree1944_4 : PotentialTree 5 :=
  potential_tree% 5 "9,10,10,11,9,10,10,11,10,11,11,12,10,11,11,12,10,11,11,12,10,11,11,12,11,11,12,12,11,12,12,13"
def tree1944_5 : PotentialTree 4 :=
  potential_tree% 4 "11,11,12,12,12,12,13,13,11,11,12,12,12,12,13,13"
def tree1944_6 : PotentialTree 4 :=
  potential_tree% 4 "12,13,12,13,13,14,13,14,13,14,13,14,14,15,14,15"
def tree1944_7 : PotentialTree 3 :=
  potential_tree% 3 "13,14,14,15,13,14,14,15"
def tree1944_8 : PotentialTree 2 :=
  potential_tree% 2 "14,14,15,15"
def tree1944_9 : PotentialTree 2 :=
  potential_tree% 2 "14,15,15,16"
def tree1944_10 : PotentialTree 1 :=
  potential_tree% 1 "15,15"
def trees1944 : (a : ℕ) → PotentialTree (h1944 a)
  | 0 => tree1944_0
  | 1 => tree1944_1
  | 2 => tree1944_2
  | 3 => tree1944_3
  | 4 => tree1944_4
  | 5 => tree1944_5
  | 6 => tree1944_6
  | 7 => tree1944_7
  | 8 => tree1944_8
  | 9 => tree1944_9
  | 10 => tree1944_10
  | _+11 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_1944 : G1At 1944 := by
  have hh : ∀ a : Fin 11, h1944 a.val = colSize 1944 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 11,
      1944 / 2^a.val < 3^(h1944 a.val) ∧ (h1944 a.val = 0 ∨ 3^(h1944 a.val-1) ≤ 1944 / 2^a.val)) a)).symm
  have hg : g 1944 = 15 := by decide +kernel
  have cert : ColumnLowerCertificate 11 h1944 15 :=
    { potential := fun a s => (trees1944 a).eval s
      initial := tree_initial_sound tree1944_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree1944_0 tree1944_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree1944_1 tree1944_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree1944_2 tree1944_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree1944_3 tree1944_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree1944_4 tree1944_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree1944_5 tree1944_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree1944_6 tree1944_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree1944_7 tree1944_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree1944_8 tree1944_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree1944_9 tree1944_10 (by decide +kernel) (by decide +kernel)
      | _+10, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree1944_10 (by decide +kernel) }
  apply certificate_g1 (height := h1944) (w := 11) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 2048 =====
namespace Erdos168G1.BaseData
def h2048 : ℕ → ℕ
  | 0 => 7
  | 1 => 7
  | 2 => 6
  | 3 => 6
  | 4 => 5
  | 5 => 4
  | 6 => 4
  | 7 => 3
  | 8 => 2
  | 9 => 2
  | 10 => 1
  | 11 => 1
  | _ => 0
def tree2048_0 : PotentialTree 7 :=
  potential_tree% 7 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7"
def tree2048_1 : PotentialTree 7 :=
  potential_tree% 7 "3,4,4,4,4,5,5,5,4,4,5,5,4,5,5,5,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7"
def tree2048_2 : PotentialTree 6 :=
  potential_tree% 6 "6,6,6,7,6,7,7,7,6,6,7,7,7,7,7,8,7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9"
def tree2048_3 : PotentialTree 6 :=
  potential_tree% 6 "8,8,8,9,8,9,9,10,9,9,9,10,9,10,10,11,8,9,8,9,9,10,9,10,9,9,9,10,9,10,10,11,9,9,9,10,9,10,10,11,10,10,10,11,10,11,11,12,9,10,9,10,10,11,10,11,10,10,10,11,10,11,11,12"
def tree2048_4 : PotentialTree 5 :=
  potential_tree% 5 "9,10,10,11,9,10,10,11,10,11,11,12,10,11,11,12,10,11,11,12,10,11,11,12,11,11,12,12,11,12,12,13"
def tree2048_5 : PotentialTree 4 :=
  potential_tree% 4 "11,11,12,12,12,12,13,13,11,11,12,12,12,12,13,13"
def tree2048_6 : PotentialTree 4 :=
  potential_tree% 4 "12,13,12,13,13,14,13,14,13,14,13,14,14,15,14,15"
def tree2048_7 : PotentialTree 3 :=
  potential_tree% 3 "13,14,14,15,13,14,14,15"
def tree2048_8 : PotentialTree 2 :=
  potential_tree% 2 "14,14,15,15"
def tree2048_9 : PotentialTree 2 :=
  potential_tree% 2 "14,15,15,16"
def tree2048_10 : PotentialTree 1 :=
  potential_tree% 1 "15,15"
def tree2048_11 : PotentialTree 1 :=
  potential_tree% 1 "15,16"
def trees2048 : (a : ℕ) → PotentialTree (h2048 a)
  | 0 => tree2048_0
  | 1 => tree2048_1
  | 2 => tree2048_2
  | 3 => tree2048_3
  | 4 => tree2048_4
  | 5 => tree2048_5
  | 6 => tree2048_6
  | 7 => tree2048_7
  | 8 => tree2048_8
  | 9 => tree2048_9
  | 10 => tree2048_10
  | 11 => tree2048_11
  | _+12 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_2048 : G1At 2048 := by
  have hh : ∀ a : Fin 12, h2048 a.val = colSize 2048 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 12,
      2048 / 2^a.val < 3^(h2048 a.val) ∧ (h2048 a.val = 0 ∨ 3^(h2048 a.val-1) ≤ 2048 / 2^a.val)) a)).symm
  have hg : g 2048 = 15 := by decide +kernel
  have cert : ColumnLowerCertificate 12 h2048 15 :=
    { potential := fun a s => (trees2048 a).eval s
      initial := tree_initial_sound tree2048_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree2048_0 tree2048_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree2048_1 tree2048_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree2048_2 tree2048_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree2048_3 tree2048_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree2048_4 tree2048_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree2048_5 tree2048_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree2048_6 tree2048_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree2048_7 tree2048_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree2048_8 tree2048_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree2048_9 tree2048_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree2048_10 tree2048_11 (by decide +kernel) (by decide +kernel)
      | _+11, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree2048_11 (by decide +kernel) }
  apply certificate_g1 (height := h2048) (w := 12) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 2187 =====
namespace Erdos168G1.BaseData
def h2187 : ℕ → ℕ
  | 0 => 8
  | 1 => 7
  | 2 => 6
  | 3 => 6
  | 4 => 5
  | 5 => 4
  | 6 => 4
  | 7 => 3
  | 8 => 2
  | 9 => 2
  | 10 => 1
  | 11 => 1
  | _ => 0
def tree2187_0 : PotentialTree 8 :=
  potential_tree% 8 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8"
def tree2187_1 : PotentialTree 7 :=
  potential_tree% 7 "4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7"
def tree2187_2 : PotentialTree 6 :=
  potential_tree% 6 "7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9,7,7,7,8,7,8,8,8,8,8,8,9,8,9,9,9,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10"
def tree2187_3 : PotentialTree 6 :=
  potential_tree% 6 "8,9,9,10,8,9,9,10,9,9,10,10,9,10,10,11,9,10,9,10,9,10,10,11,10,10,10,11,10,11,11,12,9,10,10,11,9,10,10,11,10,10,11,11,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13"
def tree2187_4 : PotentialTree 5 :=
  potential_tree% 5 "10,10,11,11,10,11,11,12,11,11,12,12,11,12,12,13,11,11,11,12,11,12,12,13,11,11,12,12,12,12,13,13"
def tree2187_5 : PotentialTree 4 :=
  potential_tree% 4 "12,12,12,13,12,13,13,14,12,12,13,13,13,13,13,14"
def tree2187_6 : PotentialTree 4 :=
  potential_tree% 4 "13,13,13,14,13,14,14,15,14,14,14,15,14,15,15,16"
def tree2187_7 : PotentialTree 3 :=
  potential_tree% 3 "14,14,15,15,14,15,15,16"
def tree2187_8 : PotentialTree 2 :=
  potential_tree% 2 "15,15,15,16"
def tree2187_9 : PotentialTree 2 :=
  potential_tree% 2 "15,16,16,17"
def tree2187_10 : PotentialTree 1 :=
  potential_tree% 1 "16,16"
def tree2187_11 : PotentialTree 1 :=
  potential_tree% 1 "16,17"
def trees2187 : (a : ℕ) → PotentialTree (h2187 a)
  | 0 => tree2187_0
  | 1 => tree2187_1
  | 2 => tree2187_2
  | 3 => tree2187_3
  | 4 => tree2187_4
  | 5 => tree2187_5
  | 6 => tree2187_6
  | 7 => tree2187_7
  | 8 => tree2187_8
  | 9 => tree2187_9
  | 10 => tree2187_10
  | 11 => tree2187_11
  | _+12 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_2187 : G1At 2187 := by
  have hh : ∀ a : Fin 12, h2187 a.val = colSize 2187 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 12,
      2187 / 2^a.val < 3^(h2187 a.val) ∧ (h2187 a.val = 0 ∨ 3^(h2187 a.val-1) ≤ 2187 / 2^a.val)) a)).symm
  have hg : g 2187 = 16 := by decide +kernel
  have cert : ColumnLowerCertificate 12 h2187 16 :=
    { potential := fun a s => (trees2187 a).eval s
      initial := tree_initial_sound tree2187_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree2187_0 tree2187_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree2187_1 tree2187_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree2187_2 tree2187_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree2187_3 tree2187_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree2187_4 tree2187_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree2187_5 tree2187_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree2187_6 tree2187_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree2187_7 tree2187_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree2187_8 tree2187_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree2187_9 tree2187_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree2187_10 tree2187_11 (by decide +kernel) (by decide +kernel)
      | _+11, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree2187_11 (by decide +kernel) }
  apply certificate_g1 (height := h2187) (w := 12) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 2304 =====
namespace Erdos168G1.BaseData
def h2304 : ℕ → ℕ
  | 0 => 8
  | 1 => 7
  | 2 => 6
  | 3 => 6
  | 4 => 5
  | 5 => 4
  | 6 => 4
  | 7 => 3
  | 8 => 3
  | 9 => 2
  | 10 => 1
  | 11 => 1
  | _ => 0
def tree2304_0 : PotentialTree 8 :=
  potential_tree% 8 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8"
def tree2304_1 : PotentialTree 7 :=
  potential_tree% 7 "4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7"
def tree2304_2 : PotentialTree 6 :=
  potential_tree% 6 "7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9,7,7,7,8,7,8,8,8,8,8,8,9,8,9,9,9,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10"
def tree2304_3 : PotentialTree 6 :=
  potential_tree% 6 "8,9,9,10,8,9,9,10,9,9,10,10,9,10,10,11,9,10,9,10,9,10,10,11,10,10,10,11,10,11,11,12,9,10,10,11,9,10,10,11,10,10,11,11,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13"
def tree2304_4 : PotentialTree 5 :=
  potential_tree% 5 "10,10,11,11,10,11,11,12,11,11,12,12,11,12,12,13,11,11,11,12,11,12,12,13,11,11,12,12,12,12,13,13"
def tree2304_5 : PotentialTree 4 :=
  potential_tree% 4 "12,12,12,13,12,13,13,14,12,12,13,13,13,13,13,14"
def tree2304_6 : PotentialTree 4 :=
  potential_tree% 4 "13,13,13,14,13,14,14,15,14,14,14,15,14,15,15,16"
def tree2304_7 : PotentialTree 3 :=
  potential_tree% 3 "14,14,15,15,14,15,15,16"
def tree2304_8 : PotentialTree 3 :=
  potential_tree% 3 "15,15,15,16,16,16,16,17"
def tree2304_9 : PotentialTree 2 :=
  potential_tree% 2 "15,16,16,17"
def tree2304_10 : PotentialTree 1 :=
  potential_tree% 1 "16,16"
def tree2304_11 : PotentialTree 1 :=
  potential_tree% 1 "16,17"
def trees2304 : (a : ℕ) → PotentialTree (h2304 a)
  | 0 => tree2304_0
  | 1 => tree2304_1
  | 2 => tree2304_2
  | 3 => tree2304_3
  | 4 => tree2304_4
  | 5 => tree2304_5
  | 6 => tree2304_6
  | 7 => tree2304_7
  | 8 => tree2304_8
  | 9 => tree2304_9
  | 10 => tree2304_10
  | 11 => tree2304_11
  | _+12 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_2304 : G1At 2304 := by
  have hh : ∀ a : Fin 12, h2304 a.val = colSize 2304 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 12,
      2304 / 2^a.val < 3^(h2304 a.val) ∧ (h2304 a.val = 0 ∨ 3^(h2304 a.val-1) ≤ 2304 / 2^a.val)) a)).symm
  have hg : g 2304 = 16 := by decide +kernel
  have cert : ColumnLowerCertificate 12 h2304 16 :=
    { potential := fun a s => (trees2304 a).eval s
      initial := tree_initial_sound tree2304_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree2304_0 tree2304_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree2304_1 tree2304_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree2304_2 tree2304_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree2304_3 tree2304_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree2304_4 tree2304_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree2304_5 tree2304_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree2304_6 tree2304_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree2304_7 tree2304_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree2304_8 tree2304_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree2304_9 tree2304_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree2304_10 tree2304_11 (by decide +kernel) (by decide +kernel)
      | _+11, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree2304_11 (by decide +kernel) }
  apply certificate_g1 (height := h2304) (w := 12) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 2592 =====
namespace Erdos168G1.BaseData
def h2592 : ℕ → ℕ
  | 0 => 8
  | 1 => 7
  | 2 => 6
  | 3 => 6
  | 4 => 5
  | 5 => 5
  | 6 => 4
  | 7 => 3
  | 8 => 3
  | 9 => 2
  | 10 => 1
  | 11 => 1
  | _ => 0
def tree2592_0 : PotentialTree 8 :=
  potential_tree% 8 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8"
def tree2592_1 : PotentialTree 7 :=
  potential_tree% 7 "4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7"
def tree2592_2 : PotentialTree 6 :=
  potential_tree% 6 "7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9,7,7,7,8,7,8,8,8,8,8,8,9,8,9,9,9,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10"
def tree2592_3 : PotentialTree 6 :=
  potential_tree% 6 "8,9,9,10,8,9,9,10,9,9,10,10,9,10,10,11,9,10,9,10,9,10,10,11,10,10,10,11,10,11,11,12,9,10,10,11,9,10,10,11,10,10,11,11,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13"
def tree2592_4 : PotentialTree 5 :=
  potential_tree% 5 "10,10,11,11,10,11,11,12,11,11,12,12,11,12,12,13,11,11,11,12,11,12,12,13,11,11,12,12,12,12,13,13"
def tree2592_5 : PotentialTree 5 :=
  potential_tree% 5 "12,12,12,13,12,13,13,14,12,12,13,13,13,13,13,14,13,13,13,14,13,14,14,15,13,13,14,14,14,14,14,15"
def tree2592_6 : PotentialTree 4 :=
  potential_tree% 4 "13,14,13,14,14,15,14,15,14,14,14,15,14,15,15,16"
def tree2592_7 : PotentialTree 3 :=
  potential_tree% 3 "14,15,15,16,14,15,15,16"
def tree2592_8 : PotentialTree 3 :=
  potential_tree% 3 "15,15,16,16,16,16,17,17"
def tree2592_9 : PotentialTree 2 :=
  potential_tree% 2 "16,17,16,17"
def tree2592_10 : PotentialTree 1 :=
  potential_tree% 1 "16,17"
def tree2592_11 : PotentialTree 1 :=
  potential_tree% 1 "16,17"
def trees2592 : (a : ℕ) → PotentialTree (h2592 a)
  | 0 => tree2592_0
  | 1 => tree2592_1
  | 2 => tree2592_2
  | 3 => tree2592_3
  | 4 => tree2592_4
  | 5 => tree2592_5
  | 6 => tree2592_6
  | 7 => tree2592_7
  | 8 => tree2592_8
  | 9 => tree2592_9
  | 10 => tree2592_10
  | 11 => tree2592_11
  | _+12 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_2592 : G1At 2592 := by
  have hh : ∀ a : Fin 12, h2592 a.val = colSize 2592 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 12,
      2592 / 2^a.val < 3^(h2592 a.val) ∧ (h2592 a.val = 0 ∨ 3^(h2592 a.val-1) ≤ 2592 / 2^a.val)) a)).symm
  have hg : g 2592 = 16 := by decide +kernel
  have cert : ColumnLowerCertificate 12 h2592 16 :=
    { potential := fun a s => (trees2592 a).eval s
      initial := tree_initial_sound tree2592_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree2592_0 tree2592_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree2592_1 tree2592_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree2592_2 tree2592_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree2592_3 tree2592_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree2592_4 tree2592_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree2592_5 tree2592_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree2592_6 tree2592_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree2592_7 tree2592_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree2592_8 tree2592_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree2592_9 tree2592_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree2592_10 tree2592_11 (by decide +kernel) (by decide +kernel)
      | _+11, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree2592_11 (by decide +kernel) }
  apply certificate_g1 (height := h2592) (w := 12) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 2916 =====
namespace Erdos168G1.BaseData
def h2916 : ℕ → ℕ
  | 0 => 8
  | 1 => 7
  | 2 => 7
  | 3 => 6
  | 4 => 5
  | 5 => 5
  | 6 => 4
  | 7 => 3
  | 8 => 3
  | 9 => 2
  | 10 => 1
  | 11 => 1
  | _ => 0
def tree2916_0 : PotentialTree 8 :=
  potential_tree% 8 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8"
def tree2916_1 : PotentialTree 7 :=
  potential_tree% 7 "4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7"
def tree2916_2 : PotentialTree 7 :=
  potential_tree% 7 "7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9,7,7,7,8,7,8,8,8,8,8,8,9,8,9,9,9,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11"
def tree2916_3 : PotentialTree 6 :=
  potential_tree% 6 "8,9,9,10,9,10,10,11,9,9,10,10,9,10,10,11,9,10,10,11,10,11,11,12,10,10,11,11,10,11,11,12,9,10,10,11,9,10,10,11,10,10,11,11,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13"
def tree2916_4 : PotentialTree 5 :=
  potential_tree% 5 "11,11,11,12,11,12,12,12,11,11,12,12,12,12,13,13,11,11,11,12,12,12,12,13,12,12,12,13,12,13,13,13"
def tree2916_5 : PotentialTree 5 :=
  potential_tree% 5 "12,13,12,13,12,13,13,14,13,13,13,14,13,14,14,15,13,14,13,14,13,14,14,15,14,14,14,15,14,15,15,16"
def tree2916_6 : PotentialTree 4 :=
  potential_tree% 4 "13,14,14,15,14,15,15,16,14,14,15,15,14,15,15,16"
def tree2916_7 : PotentialTree 3 :=
  potential_tree% 3 "15,15,15,16,15,16,16,16"
def tree2916_8 : PotentialTree 3 :=
  potential_tree% 3 "15,16,16,17,16,17,17,18"
def tree2916_9 : PotentialTree 2 :=
  potential_tree% 2 "16,17,17,17"
def tree2916_10 : PotentialTree 1 :=
  potential_tree% 1 "17,17"
def tree2916_11 : PotentialTree 1 :=
  potential_tree% 1 "17,18"
def trees2916 : (a : ℕ) → PotentialTree (h2916 a)
  | 0 => tree2916_0
  | 1 => tree2916_1
  | 2 => tree2916_2
  | 3 => tree2916_3
  | 4 => tree2916_4
  | 5 => tree2916_5
  | 6 => tree2916_6
  | 7 => tree2916_7
  | 8 => tree2916_8
  | 9 => tree2916_9
  | 10 => tree2916_10
  | 11 => tree2916_11
  | _+12 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_2916 : G1At 2916 := by
  have hh : ∀ a : Fin 12, h2916 a.val = colSize 2916 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 12,
      2916 / 2^a.val < 3^(h2916 a.val) ∧ (h2916 a.val = 0 ∨ 3^(h2916 a.val-1) ≤ 2916 / 2^a.val)) a)).symm
  have hg : g 2916 = 17 := by decide +kernel
  have cert : ColumnLowerCertificate 12 h2916 17 :=
    { potential := fun a s => (trees2916 a).eval s
      initial := tree_initial_sound tree2916_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree2916_0 tree2916_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree2916_1 tree2916_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree2916_2 tree2916_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree2916_3 tree2916_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree2916_4 tree2916_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree2916_5 tree2916_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree2916_6 tree2916_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree2916_7 tree2916_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree2916_8 tree2916_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree2916_9 tree2916_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree2916_10 tree2916_11 (by decide +kernel) (by decide +kernel)
      | _+11, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree2916_11 (by decide +kernel) }
  apply certificate_g1 (height := h2916) (w := 12) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 3072 =====
namespace Erdos168G1.BaseData
def h3072 : ℕ → ℕ
  | 0 => 8
  | 1 => 7
  | 2 => 7
  | 3 => 6
  | 4 => 5
  | 5 => 5
  | 6 => 4
  | 7 => 3
  | 8 => 3
  | 9 => 2
  | 10 => 2
  | 11 => 1
  | _ => 0
def tree3072_0 : PotentialTree 8 :=
  potential_tree% 8 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8"
def tree3072_1 : PotentialTree 7 :=
  potential_tree% 7 "4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7"
def tree3072_2 : PotentialTree 7 :=
  potential_tree% 7 "7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9,7,7,7,8,7,8,8,8,8,8,8,9,8,9,9,9,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11"
def tree3072_3 : PotentialTree 6 :=
  potential_tree% 6 "8,9,9,10,9,10,10,11,9,9,10,10,9,10,10,11,9,10,10,11,10,11,11,12,10,10,11,11,10,11,11,12,9,10,10,11,9,10,10,11,10,10,11,11,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13"
def tree3072_4 : PotentialTree 5 :=
  potential_tree% 5 "11,11,11,12,11,12,12,12,11,11,12,12,12,12,13,13,11,11,11,12,12,12,12,13,12,12,12,13,12,13,13,13"
def tree3072_5 : PotentialTree 5 :=
  potential_tree% 5 "12,13,12,13,12,13,13,14,13,13,13,14,13,14,14,15,13,14,13,14,13,14,14,15,14,14,14,15,14,15,15,16"
def tree3072_6 : PotentialTree 4 :=
  potential_tree% 4 "13,14,14,15,14,15,15,16,14,14,15,15,14,15,15,16"
def tree3072_7 : PotentialTree 3 :=
  potential_tree% 3 "15,15,15,16,15,16,16,16"
def tree3072_8 : PotentialTree 3 :=
  potential_tree% 3 "15,16,16,17,16,17,17,18"
def tree3072_9 : PotentialTree 2 :=
  potential_tree% 2 "16,17,17,17"
def tree3072_10 : PotentialTree 2 :=
  potential_tree% 2 "17,17,18,18"
def tree3072_11 : PotentialTree 1 :=
  potential_tree% 1 "17,18"
def trees3072 : (a : ℕ) → PotentialTree (h3072 a)
  | 0 => tree3072_0
  | 1 => tree3072_1
  | 2 => tree3072_2
  | 3 => tree3072_3
  | 4 => tree3072_4
  | 5 => tree3072_5
  | 6 => tree3072_6
  | 7 => tree3072_7
  | 8 => tree3072_8
  | 9 => tree3072_9
  | 10 => tree3072_10
  | 11 => tree3072_11
  | _+12 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_3072 : G1At 3072 := by
  have hh : ∀ a : Fin 12, h3072 a.val = colSize 3072 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 12,
      3072 / 2^a.val < 3^(h3072 a.val) ∧ (h3072 a.val = 0 ∨ 3^(h3072 a.val-1) ≤ 3072 / 2^a.val)) a)).symm
  have hg : g 3072 = 17 := by decide +kernel
  have cert : ColumnLowerCertificate 12 h3072 17 :=
    { potential := fun a s => (trees3072 a).eval s
      initial := tree_initial_sound tree3072_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree3072_0 tree3072_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree3072_1 tree3072_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree3072_2 tree3072_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree3072_3 tree3072_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree3072_4 tree3072_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree3072_5 tree3072_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree3072_6 tree3072_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree3072_7 tree3072_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree3072_8 tree3072_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree3072_9 tree3072_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree3072_10 tree3072_11 (by decide +kernel) (by decide +kernel)
      | _+11, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree3072_11 (by decide +kernel) }
  apply certificate_g1 (height := h3072) (w := 12) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 3456 =====
namespace Erdos168G1.BaseData
def h3456 : ℕ → ℕ
  | 0 => 8
  | 1 => 7
  | 2 => 7
  | 3 => 6
  | 4 => 5
  | 5 => 5
  | 6 => 4
  | 7 => 4
  | 8 => 3
  | 9 => 2
  | 10 => 2
  | 11 => 1
  | _ => 0
def tree3456_0 : PotentialTree 8 :=
  potential_tree% 8 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8"
def tree3456_1 : PotentialTree 7 :=
  potential_tree% 7 "4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7"
def tree3456_2 : PotentialTree 7 :=
  potential_tree% 7 "7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9,7,7,7,8,7,8,8,8,8,8,8,9,8,9,9,9,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11"
def tree3456_3 : PotentialTree 6 :=
  potential_tree% 6 "8,9,9,10,9,10,10,11,9,9,10,10,9,10,10,11,9,10,10,11,10,11,11,12,10,10,11,11,10,11,11,12,9,10,10,11,9,10,10,11,10,10,11,11,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13"
def tree3456_4 : PotentialTree 5 :=
  potential_tree% 5 "11,11,11,12,11,12,12,12,11,11,12,12,12,12,13,13,11,11,11,12,12,12,12,13,12,12,12,13,12,13,13,13"
def tree3456_5 : PotentialTree 5 :=
  potential_tree% 5 "12,13,12,13,12,13,13,14,13,13,13,14,13,14,14,15,13,14,13,14,13,14,14,15,14,14,14,15,14,15,15,16"
def tree3456_6 : PotentialTree 4 :=
  potential_tree% 4 "13,14,14,15,14,15,15,16,14,14,15,15,14,15,15,16"
def tree3456_7 : PotentialTree 4 :=
  potential_tree% 4 "15,15,15,16,15,16,16,16,16,16,16,17,16,17,17,17"
def tree3456_8 : PotentialTree 3 :=
  potential_tree% 3 "16,16,17,17,16,17,17,18"
def tree3456_9 : PotentialTree 2 :=
  potential_tree% 2 "17,17,17,18"
def tree3456_10 : PotentialTree 2 :=
  potential_tree% 2 "17,18,18,19"
def tree3456_11 : PotentialTree 1 :=
  potential_tree% 1 "18,18"
def trees3456 : (a : ℕ) → PotentialTree (h3456 a)
  | 0 => tree3456_0
  | 1 => tree3456_1
  | 2 => tree3456_2
  | 3 => tree3456_3
  | 4 => tree3456_4
  | 5 => tree3456_5
  | 6 => tree3456_6
  | 7 => tree3456_7
  | 8 => tree3456_8
  | 9 => tree3456_9
  | 10 => tree3456_10
  | 11 => tree3456_11
  | _+12 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_3456 : G1At 3456 := by
  have hh : ∀ a : Fin 12, h3456 a.val = colSize 3456 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 12,
      3456 / 2^a.val < 3^(h3456 a.val) ∧ (h3456 a.val = 0 ∨ 3^(h3456 a.val-1) ≤ 3456 / 2^a.val)) a)).symm
  have hg : g 3456 = 18 := by decide +kernel
  have cert : ColumnLowerCertificate 12 h3456 18 :=
    { potential := fun a s => (trees3456 a).eval s
      initial := tree_initial_sound tree3456_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree3456_0 tree3456_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree3456_1 tree3456_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree3456_2 tree3456_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree3456_3 tree3456_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree3456_4 tree3456_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree3456_5 tree3456_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree3456_6 tree3456_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree3456_7 tree3456_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree3456_8 tree3456_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree3456_9 tree3456_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree3456_10 tree3456_11 (by decide +kernel) (by decide +kernel)
      | _+11, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree3456_11 (by decide +kernel) }
  apply certificate_g1 (height := h3456) (w := 12) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 3888 =====
namespace Erdos168G1.BaseData
def h3888 : ℕ → ℕ
  | 0 => 8
  | 1 => 7
  | 2 => 7
  | 3 => 6
  | 4 => 6
  | 5 => 5
  | 6 => 4
  | 7 => 4
  | 8 => 3
  | 9 => 2
  | 10 => 2
  | 11 => 1
  | _ => 0
def tree3888_0 : PotentialTree 8 :=
  potential_tree% 8 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8"
def tree3888_1 : PotentialTree 7 :=
  potential_tree% 7 "4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7"
def tree3888_2 : PotentialTree 7 :=
  potential_tree% 7 "7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9,7,7,7,8,7,8,8,8,8,8,8,9,8,9,9,9,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11"
def tree3888_3 : PotentialTree 6 :=
  potential_tree% 6 "8,9,9,10,9,10,10,11,9,9,10,10,9,10,10,11,9,10,10,11,10,11,11,12,10,10,11,11,10,11,11,12,9,10,10,11,9,10,10,11,10,10,11,11,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13"
def tree3888_4 : PotentialTree 6 :=
  potential_tree% 6 "11,11,11,12,11,12,12,12,11,11,12,12,12,12,13,13,11,11,11,12,12,12,12,13,12,12,12,13,12,13,13,13,12,12,12,13,12,13,13,13,12,12,13,13,13,13,14,14,12,12,12,13,13,13,13,14,13,13,13,14,13,14,14,14"
def tree3888_5 : PotentialTree 5 :=
  potential_tree% 5 "12,13,13,14,12,13,13,14,13,14,14,15,13,14,14,15,13,14,13,14,13,14,14,15,14,14,14,15,14,15,15,16"
def tree3888_6 : PotentialTree 4 :=
  potential_tree% 4 "14,14,15,15,14,15,15,16,14,14,15,15,15,15,16,16"
def tree3888_7 : PotentialTree 4 :=
  potential_tree% 4 "15,15,15,16,16,16,16,17,16,16,16,17,17,17,17,18"
def tree3888_8 : PotentialTree 3 :=
  potential_tree% 3 "16,17,17,18,16,17,17,18"
def tree3888_9 : PotentialTree 2 :=
  potential_tree% 2 "17,17,18,18"
def tree3888_10 : PotentialTree 2 :=
  potential_tree% 2 "17,18,18,19"
def tree3888_11 : PotentialTree 1 :=
  potential_tree% 1 "18,18"
def trees3888 : (a : ℕ) → PotentialTree (h3888 a)
  | 0 => tree3888_0
  | 1 => tree3888_1
  | 2 => tree3888_2
  | 3 => tree3888_3
  | 4 => tree3888_4
  | 5 => tree3888_5
  | 6 => tree3888_6
  | 7 => tree3888_7
  | 8 => tree3888_8
  | 9 => tree3888_9
  | 10 => tree3888_10
  | 11 => tree3888_11
  | _+12 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_3888 : G1At 3888 := by
  have hh : ∀ a : Fin 12, h3888 a.val = colSize 3888 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 12,
      3888 / 2^a.val < 3^(h3888 a.val) ∧ (h3888 a.val = 0 ∨ 3^(h3888 a.val-1) ≤ 3888 / 2^a.val)) a)).symm
  have hg : g 3888 = 18 := by decide +kernel
  have cert : ColumnLowerCertificate 12 h3888 18 :=
    { potential := fun a s => (trees3888 a).eval s
      initial := tree_initial_sound tree3888_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree3888_0 tree3888_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree3888_1 tree3888_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree3888_2 tree3888_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree3888_3 tree3888_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree3888_4 tree3888_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree3888_5 tree3888_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree3888_6 tree3888_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree3888_7 tree3888_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree3888_8 tree3888_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree3888_9 tree3888_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree3888_10 tree3888_11 (by decide +kernel) (by decide +kernel)
      | _+11, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree3888_11 (by decide +kernel) }
  apply certificate_g1 (height := h3888) (w := 12) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 4096 =====
namespace Erdos168G1.BaseData
def h4096 : ℕ → ℕ
  | 0 => 8
  | 1 => 7
  | 2 => 7
  | 3 => 6
  | 4 => 6
  | 5 => 5
  | 6 => 4
  | 7 => 4
  | 8 => 3
  | 9 => 2
  | 10 => 2
  | 11 => 1
  | 12 => 1
  | _ => 0
def tree4096_0 : PotentialTree 8 :=
  potential_tree% 8 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8"
def tree4096_1 : PotentialTree 7 :=
  potential_tree% 7 "4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7"
def tree4096_2 : PotentialTree 7 :=
  potential_tree% 7 "7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9,7,7,7,8,7,8,8,8,8,8,8,9,8,9,9,9,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11"
def tree4096_3 : PotentialTree 6 :=
  potential_tree% 6 "8,9,9,10,9,10,10,11,9,9,10,10,9,10,10,11,9,10,10,11,10,11,11,12,10,10,11,11,10,11,11,12,9,10,10,11,9,10,10,11,10,10,11,11,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13"
def tree4096_4 : PotentialTree 6 :=
  potential_tree% 6 "11,11,11,12,11,12,12,12,11,11,12,12,12,12,13,13,11,11,11,12,12,12,12,13,12,12,12,13,12,13,13,13,12,12,12,13,12,13,13,13,12,12,13,13,13,13,14,14,12,12,12,13,13,13,13,14,13,13,13,14,13,14,14,14"
def tree4096_5 : PotentialTree 5 :=
  potential_tree% 5 "12,13,13,14,12,13,13,14,13,14,14,15,13,14,14,15,13,14,13,14,13,14,14,15,14,14,14,15,14,15,15,16"
def tree4096_6 : PotentialTree 4 :=
  potential_tree% 4 "14,14,15,15,14,15,15,16,14,14,15,15,15,15,16,16"
def tree4096_7 : PotentialTree 4 :=
  potential_tree% 4 "15,15,15,16,16,16,16,17,16,16,16,17,17,17,17,18"
def tree4096_8 : PotentialTree 3 :=
  potential_tree% 3 "16,17,17,18,16,17,17,18"
def tree4096_9 : PotentialTree 2 :=
  potential_tree% 2 "17,17,18,18"
def tree4096_10 : PotentialTree 2 :=
  potential_tree% 2 "17,18,18,19"
def tree4096_11 : PotentialTree 1 :=
  potential_tree% 1 "18,18"
def tree4096_12 : PotentialTree 1 :=
  potential_tree% 1 "18,19"
def trees4096 : (a : ℕ) → PotentialTree (h4096 a)
  | 0 => tree4096_0
  | 1 => tree4096_1
  | 2 => tree4096_2
  | 3 => tree4096_3
  | 4 => tree4096_4
  | 5 => tree4096_5
  | 6 => tree4096_6
  | 7 => tree4096_7
  | 8 => tree4096_8
  | 9 => tree4096_9
  | 10 => tree4096_10
  | 11 => tree4096_11
  | 12 => tree4096_12
  | _+13 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_4096 : G1At 4096 := by
  have hh : ∀ a : Fin 13, h4096 a.val = colSize 4096 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 13,
      4096 / 2^a.val < 3^(h4096 a.val) ∧ (h4096 a.val = 0 ∨ 3^(h4096 a.val-1) ≤ 4096 / 2^a.val)) a)).symm
  have hg : g 4096 = 18 := by decide +kernel
  have cert : ColumnLowerCertificate 13 h4096 18 :=
    { potential := fun a s => (trees4096 a).eval s
      initial := tree_initial_sound tree4096_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree4096_0 tree4096_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree4096_1 tree4096_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree4096_2 tree4096_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree4096_3 tree4096_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree4096_4 tree4096_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree4096_5 tree4096_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree4096_6 tree4096_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree4096_7 tree4096_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree4096_8 tree4096_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree4096_9 tree4096_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree4096_10 tree4096_11 (by decide +kernel) (by decide +kernel)
      | 11, _ => tree_step_sound tree4096_11 tree4096_12 (by decide +kernel) (by decide +kernel)
      | _+12, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree4096_12 (by decide +kernel) }
  apply certificate_g1 (height := h4096) (w := 13) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases
