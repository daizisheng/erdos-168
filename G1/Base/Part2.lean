import G1.Certificates
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
-- The linters only inspect tactic style; these files are generated.
set_option linter.all false

-- ===== cutoff 4374 =====
namespace Erdos168G1.BaseData
def h4374 : ℕ → ℕ
  | 0 => 8
  | 1 => 8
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
def tree4374_0 : PotentialTree 8 :=
  potential_tree% 8 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8"
def tree4374_1 : PotentialTree 8 :=
  potential_tree% 8 "4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8"
def tree4374_2 : PotentialTree 7 :=
  potential_tree% 7 "7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11"
def tree4374_3 : PotentialTree 6 :=
  potential_tree% 6 "9,10,9,10,9,10,10,11,10,10,10,11,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13,9,10,10,11,9,10,10,11,10,11,11,12,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13"
def tree4374_4 : PotentialTree 6 :=
  potential_tree% 6 "11,11,12,12,11,12,12,13,11,11,12,12,12,12,13,13,11,12,12,13,12,13,13,14,12,12,13,13,12,13,13,14,12,12,13,13,12,13,13,14,12,12,13,13,13,13,14,14,12,13,13,14,13,14,14,15,13,13,14,14,13,14,14,15"
def tree4374_5 : PotentialTree 5 :=
  potential_tree% 5 "13,13,13,14,13,14,14,14,14,14,14,15,14,15,15,15,13,14,13,14,14,15,14,15,14,14,14,15,15,15,15,16"
def tree4374_6 : PotentialTree 4 :=
  potential_tree% 4 "14,15,15,16,14,15,15,16,15,15,16,16,15,16,16,17"
def tree4374_7 : PotentialTree 4 :=
  potential_tree% 4 "15,15,16,16,16,16,17,17,16,16,17,17,17,17,18,18"
def tree4374_8 : PotentialTree 3 :=
  potential_tree% 3 "16,17,17,18,17,18,17,18"
def tree4374_9 : PotentialTree 2 :=
  potential_tree% 2 "17,18,18,18"
def tree4374_10 : PotentialTree 2 :=
  potential_tree% 2 "18,18,19,19"
def tree4374_11 : PotentialTree 1 :=
  potential_tree% 1 "18,19"
def tree4374_12 : PotentialTree 1 :=
  potential_tree% 1 "18,19"
def trees4374 : (a : ℕ) → PotentialTree (h4374 a)
  | 0 => tree4374_0
  | 1 => tree4374_1
  | 2 => tree4374_2
  | 3 => tree4374_3
  | 4 => tree4374_4
  | 5 => tree4374_5
  | 6 => tree4374_6
  | 7 => tree4374_7
  | 8 => tree4374_8
  | 9 => tree4374_9
  | 10 => tree4374_10
  | 11 => tree4374_11
  | 12 => tree4374_12
  | _+13 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_4374 : G1At 4374 := by
  have hh : ∀ a : Fin 13, h4374 a.val = colSize 4374 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 13,
      4374 / 2^a.val < 3^(h4374 a.val) ∧ (h4374 a.val = 0 ∨ 3^(h4374 a.val-1) ≤ 4374 / 2^a.val)) a)).symm
  have hg : g 4374 = 18 := by decide +kernel
  have cert : ColumnLowerCertificate 13 h4374 18 :=
    { potential := fun a s => (trees4374 a).eval s
      initial := tree_initial_sound tree4374_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree4374_0 tree4374_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree4374_1 tree4374_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree4374_2 tree4374_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree4374_3 tree4374_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree4374_4 tree4374_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree4374_5 tree4374_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree4374_6 tree4374_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree4374_7 tree4374_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree4374_8 tree4374_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree4374_9 tree4374_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree4374_10 tree4374_11 (by decide +kernel) (by decide +kernel)
      | 11, _ => tree_step_sound tree4374_11 tree4374_12 (by decide +kernel) (by decide +kernel)
      | _+12, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree4374_12 (by decide +kernel) }
  apply certificate_g1 (height := h4374) (w := 13) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 4608 =====
namespace Erdos168G1.BaseData
def h4608 : ℕ → ℕ
  | 0 => 8
  | 1 => 8
  | 2 => 7
  | 3 => 6
  | 4 => 6
  | 5 => 5
  | 6 => 4
  | 7 => 4
  | 8 => 3
  | 9 => 3
  | 10 => 2
  | 11 => 1
  | 12 => 1
  | _ => 0
def tree4608_0 : PotentialTree 8 :=
  potential_tree% 8 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8"
def tree4608_1 : PotentialTree 8 :=
  potential_tree% 8 "4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8"
def tree4608_2 : PotentialTree 7 :=
  potential_tree% 7 "7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11"
def tree4608_3 : PotentialTree 6 :=
  potential_tree% 6 "9,10,9,10,9,10,10,11,10,10,10,11,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13,9,10,10,11,9,10,10,11,10,11,11,12,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13"
def tree4608_4 : PotentialTree 6 :=
  potential_tree% 6 "11,11,12,12,11,12,12,13,11,11,12,12,12,12,13,13,11,12,12,13,12,13,13,14,12,12,13,13,12,13,13,14,12,12,13,13,12,13,13,14,12,12,13,13,13,13,14,14,12,13,13,14,13,14,14,15,13,13,14,14,13,14,14,15"
def tree4608_5 : PotentialTree 5 :=
  potential_tree% 5 "13,13,13,14,13,14,14,14,14,14,14,15,14,15,15,15,13,14,13,14,14,15,14,15,14,14,14,15,15,15,15,16"
def tree4608_6 : PotentialTree 4 :=
  potential_tree% 4 "14,15,15,16,14,15,15,16,15,15,16,16,15,16,16,17"
def tree4608_7 : PotentialTree 4 :=
  potential_tree% 4 "15,15,16,16,16,16,17,17,16,16,17,17,17,17,18,18"
def tree4608_8 : PotentialTree 3 :=
  potential_tree% 3 "16,17,17,18,17,18,17,18"
def tree4608_9 : PotentialTree 3 :=
  potential_tree% 3 "17,18,18,18,18,19,19,19"
def tree4608_10 : PotentialTree 2 :=
  potential_tree% 2 "18,19,19,19"
def tree4608_11 : PotentialTree 1 :=
  potential_tree% 1 "19,19"
def tree4608_12 : PotentialTree 1 :=
  potential_tree% 1 "19,20"
def trees4608 : (a : ℕ) → PotentialTree (h4608 a)
  | 0 => tree4608_0
  | 1 => tree4608_1
  | 2 => tree4608_2
  | 3 => tree4608_3
  | 4 => tree4608_4
  | 5 => tree4608_5
  | 6 => tree4608_6
  | 7 => tree4608_7
  | 8 => tree4608_8
  | 9 => tree4608_9
  | 10 => tree4608_10
  | 11 => tree4608_11
  | 12 => tree4608_12
  | _+13 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_4608 : G1At 4608 := by
  have hh : ∀ a : Fin 13, h4608 a.val = colSize 4608 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 13,
      4608 / 2^a.val < 3^(h4608 a.val) ∧ (h4608 a.val = 0 ∨ 3^(h4608 a.val-1) ≤ 4608 / 2^a.val)) a)).symm
  have hg : g 4608 = 19 := by decide +kernel
  have cert : ColumnLowerCertificate 13 h4608 19 :=
    { potential := fun a s => (trees4608 a).eval s
      initial := tree_initial_sound tree4608_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree4608_0 tree4608_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree4608_1 tree4608_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree4608_2 tree4608_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree4608_3 tree4608_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree4608_4 tree4608_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree4608_5 tree4608_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree4608_6 tree4608_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree4608_7 tree4608_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree4608_8 tree4608_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree4608_9 tree4608_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree4608_10 tree4608_11 (by decide +kernel) (by decide +kernel)
      | 11, _ => tree_step_sound tree4608_11 tree4608_12 (by decide +kernel) (by decide +kernel)
      | _+12, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree4608_12 (by decide +kernel) }
  apply certificate_g1 (height := h4608) (w := 13) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 5184 =====
namespace Erdos168G1.BaseData
def h5184 : ℕ → ℕ
  | 0 => 8
  | 1 => 8
  | 2 => 7
  | 3 => 6
  | 4 => 6
  | 5 => 5
  | 6 => 5
  | 7 => 4
  | 8 => 3
  | 9 => 3
  | 10 => 2
  | 11 => 1
  | 12 => 1
  | _ => 0
def tree5184_0 : PotentialTree 8 :=
  potential_tree% 8 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8"
def tree5184_1 : PotentialTree 8 :=
  potential_tree% 8 "4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8"
def tree5184_2 : PotentialTree 7 :=
  potential_tree% 7 "7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11"
def tree5184_3 : PotentialTree 6 :=
  potential_tree% 6 "9,10,9,10,9,10,10,11,10,10,10,11,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13,9,10,10,11,9,10,10,11,10,11,11,12,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13"
def tree5184_4 : PotentialTree 6 :=
  potential_tree% 6 "11,11,12,12,11,12,12,13,11,11,12,12,12,12,13,13,11,12,12,13,12,13,13,14,12,12,13,13,12,13,13,14,12,12,13,13,12,13,13,14,12,12,13,13,13,13,14,14,12,13,13,14,13,14,14,15,13,13,14,14,13,14,14,15"
def tree5184_5 : PotentialTree 5 :=
  potential_tree% 5 "13,13,13,14,13,14,14,14,14,14,14,15,14,15,15,15,13,14,13,14,14,15,14,15,14,14,14,15,15,15,15,16"
def tree5184_6 : PotentialTree 5 :=
  potential_tree% 5 "14,15,15,16,14,15,15,16,15,15,16,16,15,16,16,17,15,16,16,17,15,16,16,17,16,16,17,17,16,17,17,18"
def tree5184_7 : PotentialTree 4 :=
  potential_tree% 4 "16,16,16,17,17,17,17,18,16,16,17,17,17,17,18,18"
def tree5184_8 : PotentialTree 3 :=
  potential_tree% 3 "17,18,17,18,17,18,18,19"
def tree5184_9 : PotentialTree 3 :=
  potential_tree% 3 "17,18,18,19,18,19,19,20"
def tree5184_10 : PotentialTree 2 :=
  potential_tree% 2 "18,19,19,19"
def tree5184_11 : PotentialTree 1 :=
  potential_tree% 1 "19,19"
def tree5184_12 : PotentialTree 1 :=
  potential_tree% 1 "19,20"
def trees5184 : (a : ℕ) → PotentialTree (h5184 a)
  | 0 => tree5184_0
  | 1 => tree5184_1
  | 2 => tree5184_2
  | 3 => tree5184_3
  | 4 => tree5184_4
  | 5 => tree5184_5
  | 6 => tree5184_6
  | 7 => tree5184_7
  | 8 => tree5184_8
  | 9 => tree5184_9
  | 10 => tree5184_10
  | 11 => tree5184_11
  | 12 => tree5184_12
  | _+13 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_5184 : G1At 5184 := by
  have hh : ∀ a : Fin 13, h5184 a.val = colSize 5184 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 13,
      5184 / 2^a.val < 3^(h5184 a.val) ∧ (h5184 a.val = 0 ∨ 3^(h5184 a.val-1) ≤ 5184 / 2^a.val)) a)).symm
  have hg : g 5184 = 19 := by decide +kernel
  have cert : ColumnLowerCertificate 13 h5184 19 :=
    { potential := fun a s => (trees5184 a).eval s
      initial := tree_initial_sound tree5184_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree5184_0 tree5184_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree5184_1 tree5184_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree5184_2 tree5184_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree5184_3 tree5184_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree5184_4 tree5184_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree5184_5 tree5184_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree5184_6 tree5184_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree5184_7 tree5184_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree5184_8 tree5184_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree5184_9 tree5184_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree5184_10 tree5184_11 (by decide +kernel) (by decide +kernel)
      | 11, _ => tree_step_sound tree5184_11 tree5184_12 (by decide +kernel) (by decide +kernel)
      | _+12, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree5184_12 (by decide +kernel) }
  apply certificate_g1 (height := h5184) (w := 13) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 5832 =====
namespace Erdos168G1.BaseData
def h5832 : ℕ → ℕ
  | 0 => 8
  | 1 => 8
  | 2 => 7
  | 3 => 7
  | 4 => 6
  | 5 => 5
  | 6 => 5
  | 7 => 4
  | 8 => 3
  | 9 => 3
  | 10 => 2
  | 11 => 1
  | 12 => 1
  | _ => 0
def tree5832_0 : PotentialTree 8 :=
  potential_tree% 8 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8"
def tree5832_1 : PotentialTree 8 :=
  potential_tree% 8 "4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8"
def tree5832_2 : PotentialTree 7 :=
  potential_tree% 7 "7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11"
def tree5832_3 : PotentialTree 7 :=
  potential_tree% 7 "9,10,9,10,9,10,10,11,10,10,10,11,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13,9,10,10,11,9,10,10,11,10,11,11,12,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13,11,12,11,12,11,12,12,13,12,12,12,13,12,13,13,14,10,11,11,12,10,11,11,12,11,12,12,13,11,12,12,13,11,12,11,12,11,12,12,13,12,12,12,13,12,13,13,14"
def tree5832_4 : PotentialTree 6 :=
  potential_tree% 6 "11,11,12,12,11,12,12,13,11,11,12,12,12,12,13,13,12,12,13,13,12,13,13,14,12,12,13,13,13,13,14,14,12,12,13,13,12,13,13,14,12,12,13,13,13,13,14,14,12,13,13,14,13,14,14,15,13,13,14,14,13,14,14,15"
def tree5832_5 : PotentialTree 5 :=
  potential_tree% 5 "13,13,13,14,14,14,14,15,14,14,14,15,15,15,15,16,13,14,13,14,14,15,14,15,14,14,14,15,15,15,15,16"
def tree5832_6 : PotentialTree 5 :=
  potential_tree% 5 "14,15,15,16,14,15,15,16,15,16,16,17,15,16,16,17,15,16,16,17,15,16,16,17,16,17,17,18,16,17,17,18"
def tree5832_7 : PotentialTree 4 :=
  potential_tree% 4 "16,16,17,17,17,17,18,18,16,16,17,17,17,17,18,18"
def tree5832_8 : PotentialTree 3 :=
  potential_tree% 3 "17,18,17,18,18,19,18,19"
def tree5832_9 : PotentialTree 3 :=
  potential_tree% 3 "17,18,18,19,18,19,19,20"
def tree5832_10 : PotentialTree 2 :=
  potential_tree% 2 "18,19,19,19"
def tree5832_11 : PotentialTree 1 :=
  potential_tree% 1 "19,19"
def tree5832_12 : PotentialTree 1 :=
  potential_tree% 1 "19,20"
def trees5832 : (a : ℕ) → PotentialTree (h5832 a)
  | 0 => tree5832_0
  | 1 => tree5832_1
  | 2 => tree5832_2
  | 3 => tree5832_3
  | 4 => tree5832_4
  | 5 => tree5832_5
  | 6 => tree5832_6
  | 7 => tree5832_7
  | 8 => tree5832_8
  | 9 => tree5832_9
  | 10 => tree5832_10
  | 11 => tree5832_11
  | 12 => tree5832_12
  | _+13 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_5832 : G1At 5832 := by
  have hh : ∀ a : Fin 13, h5832 a.val = colSize 5832 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 13,
      5832 / 2^a.val < 3^(h5832 a.val) ∧ (h5832 a.val = 0 ∨ 3^(h5832 a.val-1) ≤ 5832 / 2^a.val)) a)).symm
  have hg : g 5832 = 19 := by decide +kernel
  have cert : ColumnLowerCertificate 13 h5832 19 :=
    { potential := fun a s => (trees5832 a).eval s
      initial := tree_initial_sound tree5832_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree5832_0 tree5832_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree5832_1 tree5832_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree5832_2 tree5832_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree5832_3 tree5832_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree5832_4 tree5832_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree5832_5 tree5832_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree5832_6 tree5832_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree5832_7 tree5832_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree5832_8 tree5832_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree5832_9 tree5832_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree5832_10 tree5832_11 (by decide +kernel) (by decide +kernel)
      | 11, _ => tree_step_sound tree5832_11 tree5832_12 (by decide +kernel) (by decide +kernel)
      | _+12, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree5832_12 (by decide +kernel) }
  apply certificate_g1 (height := h5832) (w := 13) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 6144 =====
namespace Erdos168G1.BaseData
def h6144 : ℕ → ℕ
  | 0 => 8
  | 1 => 8
  | 2 => 7
  | 3 => 7
  | 4 => 6
  | 5 => 5
  | 6 => 5
  | 7 => 4
  | 8 => 3
  | 9 => 3
  | 10 => 2
  | 11 => 2
  | 12 => 1
  | _ => 0
def tree6144_0 : PotentialTree 8 :=
  potential_tree% 8 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8"
def tree6144_1 : PotentialTree 8 :=
  potential_tree% 8 "4,4,5,5,4,5,5,5,5,5,6,6,5,6,6,6,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8"
def tree6144_2 : PotentialTree 7 :=
  potential_tree% 7 "7,7,7,8,7,8,8,8,7,7,8,8,8,8,8,9,7,7,7,8,8,8,8,9,8,8,8,9,8,9,9,9,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11"
def tree6144_3 : PotentialTree 7 :=
  potential_tree% 7 "9,10,9,10,9,10,10,11,10,10,10,11,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13,9,10,10,11,9,10,10,11,10,11,11,12,10,11,11,12,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13,10,11,10,11,10,11,11,12,11,11,11,12,11,12,12,13,11,12,11,12,11,12,12,13,12,12,12,13,12,13,13,14,10,11,11,12,10,11,11,12,11,12,12,13,11,12,12,13,11,12,11,12,11,12,12,13,12,12,12,13,12,13,13,14"
def tree6144_4 : PotentialTree 6 :=
  potential_tree% 6 "11,11,12,12,11,12,12,13,11,11,12,12,12,12,13,13,12,12,13,13,12,13,13,14,12,12,13,13,13,13,14,14,12,12,13,13,12,13,13,14,12,12,13,13,13,13,14,14,12,13,13,14,13,14,14,15,13,13,14,14,13,14,14,15"
def tree6144_5 : PotentialTree 5 :=
  potential_tree% 5 "13,13,13,14,14,14,14,15,14,14,14,15,15,15,15,16,13,14,13,14,14,15,14,15,14,14,14,15,15,15,15,16"
def tree6144_6 : PotentialTree 5 :=
  potential_tree% 5 "14,15,15,16,14,15,15,16,15,16,16,17,15,16,16,17,15,16,16,17,15,16,16,17,16,17,17,18,16,17,17,18"
def tree6144_7 : PotentialTree 4 :=
  potential_tree% 4 "16,16,17,17,17,17,18,18,16,16,17,17,17,17,18,18"
def tree6144_8 : PotentialTree 3 :=
  potential_tree% 3 "17,18,17,18,18,19,18,19"
def tree6144_9 : PotentialTree 3 :=
  potential_tree% 3 "17,18,18,19,18,19,19,20"
def tree6144_10 : PotentialTree 2 :=
  potential_tree% 2 "18,19,19,19"
def tree6144_11 : PotentialTree 2 :=
  potential_tree% 2 "19,19,20,20"
def tree6144_12 : PotentialTree 1 :=
  potential_tree% 1 "19,20"
def trees6144 : (a : ℕ) → PotentialTree (h6144 a)
  | 0 => tree6144_0
  | 1 => tree6144_1
  | 2 => tree6144_2
  | 3 => tree6144_3
  | 4 => tree6144_4
  | 5 => tree6144_5
  | 6 => tree6144_6
  | 7 => tree6144_7
  | 8 => tree6144_8
  | 9 => tree6144_9
  | 10 => tree6144_10
  | 11 => tree6144_11
  | 12 => tree6144_12
  | _+13 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_6144 : G1At 6144 := by
  have hh : ∀ a : Fin 13, h6144 a.val = colSize 6144 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 13,
      6144 / 2^a.val < 3^(h6144 a.val) ∧ (h6144 a.val = 0 ∨ 3^(h6144 a.val-1) ≤ 6144 / 2^a.val)) a)).symm
  have hg : g 6144 = 19 := by decide +kernel
  have cert : ColumnLowerCertificate 13 h6144 19 :=
    { potential := fun a s => (trees6144 a).eval s
      initial := tree_initial_sound tree6144_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree6144_0 tree6144_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree6144_1 tree6144_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree6144_2 tree6144_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree6144_3 tree6144_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree6144_4 tree6144_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree6144_5 tree6144_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree6144_6 tree6144_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree6144_7 tree6144_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree6144_8 tree6144_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree6144_9 tree6144_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree6144_10 tree6144_11 (by decide +kernel) (by decide +kernel)
      | 11, _ => tree_step_sound tree6144_11 tree6144_12 (by decide +kernel) (by decide +kernel)
      | _+12, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree6144_12 (by decide +kernel) }
  apply certificate_g1 (height := h6144) (w := 13) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 6561 =====
namespace Erdos168G1.BaseData
def h6561 : ℕ → ℕ
  | 0 => 9
  | 1 => 8
  | 2 => 7
  | 3 => 7
  | 4 => 6
  | 5 => 5
  | 6 => 5
  | 7 => 4
  | 8 => 3
  | 9 => 3
  | 10 => 2
  | 11 => 2
  | 12 => 1
  | _ => 0
def tree6561_0 : PotentialTree 9 :=
  potential_tree% 9 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,5,6,6,7,6,7,7,8,6,7,7,8,7,8,8,9"
def tree6561_1 : PotentialTree 8 :=
  potential_tree% 8 "4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8"
def tree6561_2 : PotentialTree 7 :=
  potential_tree% 7 "8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,10,10,10,11,10,10,10,11,10,11,11,11"
def tree6561_3 : PotentialTree 7 :=
  potential_tree% 7 "9,10,10,11,10,11,11,12,10,10,11,11,10,11,11,12,10,11,10,11,11,12,11,12,11,11,11,12,11,12,12,13,10,11,11,12,10,11,11,12,11,11,12,12,11,12,12,13,11,12,11,12,11,12,12,13,12,12,12,13,12,13,13,14,10,11,11,12,11,12,12,13,11,11,12,12,11,12,12,13,11,12,11,12,12,13,12,13,12,12,12,13,12,13,13,14,11,12,12,13,11,12,12,13,12,12,13,13,12,13,13,14,12,13,12,13,12,13,13,14,13,13,13,14,13,14,14,15"
def tree6561_4 : PotentialTree 6 :=
  potential_tree% 6 "12,12,12,13,12,13,13,14,12,12,13,13,13,13,14,14,13,13,13,14,13,14,14,15,13,13,14,14,14,14,15,15,12,13,13,14,12,13,13,14,13,13,14,14,13,14,14,15,13,13,13,14,13,14,14,15,14,14,14,15,14,15,15,15"
def tree6561_5 : PotentialTree 5 :=
  potential_tree% 5 "14,14,14,15,14,15,15,16,14,14,15,15,15,15,16,16,14,15,14,15,15,16,15,16,15,15,15,16,15,16,16,17"
def tree6561_6 : PotentialTree 5 :=
  potential_tree% 5 "15,16,15,16,15,16,16,17,16,16,16,17,16,17,17,18,16,17,16,17,16,17,17,18,17,17,17,18,17,18,18,19"
def tree6561_7 : PotentialTree 4 :=
  potential_tree% 4 "16,17,17,18,17,18,18,19,17,17,18,18,17,18,18,19"
def tree6561_8 : PotentialTree 3 :=
  potential_tree% 3 "18,18,18,19,18,19,19,19"
def tree6561_9 : PotentialTree 3 :=
  potential_tree% 3 "18,19,19,20,19,20,20,21"
def tree6561_10 : PotentialTree 2 :=
  potential_tree% 2 "19,20,20,20"
def tree6561_11 : PotentialTree 2 :=
  potential_tree% 2 "20,20,21,21"
def tree6561_12 : PotentialTree 1 :=
  potential_tree% 1 "20,21"
def trees6561 : (a : ℕ) → PotentialTree (h6561 a)
  | 0 => tree6561_0
  | 1 => tree6561_1
  | 2 => tree6561_2
  | 3 => tree6561_3
  | 4 => tree6561_4
  | 5 => tree6561_5
  | 6 => tree6561_6
  | 7 => tree6561_7
  | 8 => tree6561_8
  | 9 => tree6561_9
  | 10 => tree6561_10
  | 11 => tree6561_11
  | 12 => tree6561_12
  | _+13 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_6561 : G1At 6561 := by
  have hh : ∀ a : Fin 13, h6561 a.val = colSize 6561 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 13,
      6561 / 2^a.val < 3^(h6561 a.val) ∧ (h6561 a.val = 0 ∨ 3^(h6561 a.val-1) ≤ 6561 / 2^a.val)) a)).symm
  have hg : g 6561 = 20 := by decide +kernel
  have cert : ColumnLowerCertificate 13 h6561 20 :=
    { potential := fun a s => (trees6561 a).eval s
      initial := tree_initial_sound tree6561_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree6561_0 tree6561_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree6561_1 tree6561_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree6561_2 tree6561_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree6561_3 tree6561_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree6561_4 tree6561_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree6561_5 tree6561_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree6561_6 tree6561_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree6561_7 tree6561_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree6561_8 tree6561_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree6561_9 tree6561_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree6561_10 tree6561_11 (by decide +kernel) (by decide +kernel)
      | 11, _ => tree_step_sound tree6561_11 tree6561_12 (by decide +kernel) (by decide +kernel)
      | _+12, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree6561_12 (by decide +kernel) }
  apply certificate_g1 (height := h6561) (w := 13) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 6912 =====
namespace Erdos168G1.BaseData
def h6912 : ℕ → ℕ
  | 0 => 9
  | 1 => 8
  | 2 => 7
  | 3 => 7
  | 4 => 6
  | 5 => 5
  | 6 => 5
  | 7 => 4
  | 8 => 4
  | 9 => 3
  | 10 => 2
  | 11 => 2
  | 12 => 1
  | _ => 0
def tree6912_0 : PotentialTree 9 :=
  potential_tree% 9 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,5,6,6,7,6,7,7,8,6,7,7,8,7,8,8,9"
def tree6912_1 : PotentialTree 8 :=
  potential_tree% 8 "4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8"
def tree6912_2 : PotentialTree 7 :=
  potential_tree% 7 "8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,10,10,10,11,10,10,10,11,10,11,11,11"
def tree6912_3 : PotentialTree 7 :=
  potential_tree% 7 "9,10,10,11,10,11,11,12,10,10,11,11,10,11,11,12,10,11,10,11,11,12,11,12,11,11,11,12,11,12,12,13,10,11,11,12,10,11,11,12,11,11,12,12,11,12,12,13,11,12,11,12,11,12,12,13,12,12,12,13,12,13,13,14,10,11,11,12,11,12,12,13,11,11,12,12,11,12,12,13,11,12,11,12,12,13,12,13,12,12,12,13,12,13,13,14,11,12,12,13,11,12,12,13,12,12,13,13,12,13,13,14,12,13,12,13,12,13,13,14,13,13,13,14,13,14,14,15"
def tree6912_4 : PotentialTree 6 :=
  potential_tree% 6 "12,12,12,13,12,13,13,14,12,12,13,13,13,13,14,14,13,13,13,14,13,14,14,15,13,13,14,14,14,14,15,15,12,13,13,14,12,13,13,14,13,13,14,14,13,14,14,15,13,13,13,14,13,14,14,15,14,14,14,15,14,15,15,15"
def tree6912_5 : PotentialTree 5 :=
  potential_tree% 5 "14,14,14,15,14,15,15,16,14,14,15,15,15,15,16,16,14,15,14,15,15,16,15,16,15,15,15,16,15,16,16,17"
def tree6912_6 : PotentialTree 5 :=
  potential_tree% 5 "15,16,15,16,15,16,16,17,16,16,16,17,16,17,17,18,16,17,16,17,16,17,17,18,17,17,17,18,17,18,18,19"
def tree6912_7 : PotentialTree 4 :=
  potential_tree% 4 "16,17,17,18,17,18,18,19,17,17,18,18,17,18,18,19"
def tree6912_8 : PotentialTree 4 :=
  potential_tree% 4 "18,18,18,19,18,19,19,19,19,19,19,20,19,20,20,20"
def tree6912_9 : PotentialTree 3 :=
  potential_tree% 3 "19,19,20,20,19,20,20,21"
def tree6912_10 : PotentialTree 2 :=
  potential_tree% 2 "20,20,20,21"
def tree6912_11 : PotentialTree 2 :=
  potential_tree% 2 "20,21,21,22"
def tree6912_12 : PotentialTree 1 :=
  potential_tree% 1 "21,21"
def trees6912 : (a : ℕ) → PotentialTree (h6912 a)
  | 0 => tree6912_0
  | 1 => tree6912_1
  | 2 => tree6912_2
  | 3 => tree6912_3
  | 4 => tree6912_4
  | 5 => tree6912_5
  | 6 => tree6912_6
  | 7 => tree6912_7
  | 8 => tree6912_8
  | 9 => tree6912_9
  | 10 => tree6912_10
  | 11 => tree6912_11
  | 12 => tree6912_12
  | _+13 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_6912 : G1At 6912 := by
  have hh : ∀ a : Fin 13, h6912 a.val = colSize 6912 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 13,
      6912 / 2^a.val < 3^(h6912 a.val) ∧ (h6912 a.val = 0 ∨ 3^(h6912 a.val-1) ≤ 6912 / 2^a.val)) a)).symm
  have hg : g 6912 = 21 := by decide +kernel
  have cert : ColumnLowerCertificate 13 h6912 21 :=
    { potential := fun a s => (trees6912 a).eval s
      initial := tree_initial_sound tree6912_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree6912_0 tree6912_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree6912_1 tree6912_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree6912_2 tree6912_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree6912_3 tree6912_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree6912_4 tree6912_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree6912_5 tree6912_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree6912_6 tree6912_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree6912_7 tree6912_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree6912_8 tree6912_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree6912_9 tree6912_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree6912_10 tree6912_11 (by decide +kernel) (by decide +kernel)
      | 11, _ => tree_step_sound tree6912_11 tree6912_12 (by decide +kernel) (by decide +kernel)
      | _+12, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree6912_12 (by decide +kernel) }
  apply certificate_g1 (height := h6912) (w := 13) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 7776 =====
namespace Erdos168G1.BaseData
def h7776 : ℕ → ℕ
  | 0 => 9
  | 1 => 8
  | 2 => 7
  | 3 => 7
  | 4 => 6
  | 5 => 6
  | 6 => 5
  | 7 => 4
  | 8 => 4
  | 9 => 3
  | 10 => 2
  | 11 => 2
  | 12 => 1
  | _ => 0
def tree7776_0 : PotentialTree 9 :=
  potential_tree% 9 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,5,6,6,7,6,7,7,8,6,7,7,8,7,8,8,9"
def tree7776_1 : PotentialTree 8 :=
  potential_tree% 8 "4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8"
def tree7776_2 : PotentialTree 7 :=
  potential_tree% 7 "8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,10,10,10,11,10,10,10,11,10,11,11,11"
def tree7776_3 : PotentialTree 7 :=
  potential_tree% 7 "9,10,10,11,10,11,11,12,10,10,11,11,10,11,11,12,10,11,10,11,11,12,11,12,11,11,11,12,11,12,12,13,10,11,11,12,10,11,11,12,11,11,12,12,11,12,12,13,11,12,11,12,11,12,12,13,12,12,12,13,12,13,13,14,10,11,11,12,11,12,12,13,11,11,12,12,11,12,12,13,11,12,11,12,12,13,12,13,12,12,12,13,12,13,13,14,11,12,12,13,11,12,12,13,12,12,13,13,12,13,13,14,12,13,12,13,12,13,13,14,13,13,13,14,13,14,14,15"
def tree7776_4 : PotentialTree 6 :=
  potential_tree% 6 "12,12,12,13,12,13,13,14,12,12,13,13,13,13,14,14,13,13,13,14,13,14,14,15,13,13,14,14,14,14,15,15,12,13,13,14,12,13,13,14,13,13,14,14,13,14,14,15,13,13,13,14,13,14,14,15,14,14,14,15,14,15,15,15"
def tree7776_5 : PotentialTree 6 :=
  potential_tree% 6 "14,14,14,15,14,15,15,16,14,14,15,15,15,15,16,16,14,15,14,15,15,16,15,16,15,15,15,16,15,16,16,17,15,15,15,16,15,16,16,17,15,15,16,16,16,16,17,17,15,16,15,16,16,17,16,17,16,16,16,17,16,17,17,18"
def tree7776_6 : PotentialTree 5 :=
  potential_tree% 5 "15,16,16,17,15,16,16,17,16,17,17,18,16,17,17,18,16,17,16,17,16,17,17,18,17,17,17,18,17,18,18,19"
def tree7776_7 : PotentialTree 4 :=
  potential_tree% 4 "17,17,18,18,17,18,18,19,17,17,18,18,18,18,19,19"
def tree7776_8 : PotentialTree 4 :=
  potential_tree% 4 "18,18,18,19,19,19,19,20,19,19,19,20,20,20,20,21"
def tree7776_9 : PotentialTree 3 :=
  potential_tree% 3 "19,20,20,21,19,20,20,21"
def tree7776_10 : PotentialTree 2 :=
  potential_tree% 2 "20,20,21,21"
def tree7776_11 : PotentialTree 2 :=
  potential_tree% 2 "20,21,21,22"
def tree7776_12 : PotentialTree 1 :=
  potential_tree% 1 "21,21"
def trees7776 : (a : ℕ) → PotentialTree (h7776 a)
  | 0 => tree7776_0
  | 1 => tree7776_1
  | 2 => tree7776_2
  | 3 => tree7776_3
  | 4 => tree7776_4
  | 5 => tree7776_5
  | 6 => tree7776_6
  | 7 => tree7776_7
  | 8 => tree7776_8
  | 9 => tree7776_9
  | 10 => tree7776_10
  | 11 => tree7776_11
  | 12 => tree7776_12
  | _+13 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_7776 : G1At 7776 := by
  have hh : ∀ a : Fin 13, h7776 a.val = colSize 7776 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 13,
      7776 / 2^a.val < 3^(h7776 a.val) ∧ (h7776 a.val = 0 ∨ 3^(h7776 a.val-1) ≤ 7776 / 2^a.val)) a)).symm
  have hg : g 7776 = 21 := by decide +kernel
  have cert : ColumnLowerCertificate 13 h7776 21 :=
    { potential := fun a s => (trees7776 a).eval s
      initial := tree_initial_sound tree7776_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree7776_0 tree7776_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree7776_1 tree7776_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree7776_2 tree7776_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree7776_3 tree7776_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree7776_4 tree7776_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree7776_5 tree7776_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree7776_6 tree7776_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree7776_7 tree7776_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree7776_8 tree7776_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree7776_9 tree7776_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree7776_10 tree7776_11 (by decide +kernel) (by decide +kernel)
      | 11, _ => tree_step_sound tree7776_11 tree7776_12 (by decide +kernel) (by decide +kernel)
      | _+12, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree7776_12 (by decide +kernel) }
  apply certificate_g1 (height := h7776) (w := 13) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 8192 =====
namespace Erdos168G1.BaseData
def h8192 : ℕ → ℕ
  | 0 => 9
  | 1 => 8
  | 2 => 7
  | 3 => 7
  | 4 => 6
  | 5 => 6
  | 6 => 5
  | 7 => 4
  | 8 => 4
  | 9 => 3
  | 10 => 2
  | 11 => 2
  | 12 => 1
  | 13 => 1
  | _ => 0
def tree8192_0 : PotentialTree 9 :=
  potential_tree% 9 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,5,6,6,7,6,7,7,8,6,7,7,8,7,8,8,9"
def tree8192_1 : PotentialTree 8 :=
  potential_tree% 8 "4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8"
def tree8192_2 : PotentialTree 7 :=
  potential_tree% 7 "8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,10,10,10,11,10,10,10,11,10,11,11,11"
def tree8192_3 : PotentialTree 7 :=
  potential_tree% 7 "9,10,10,11,10,11,11,12,10,10,11,11,10,11,11,12,10,11,10,11,11,12,11,12,11,11,11,12,11,12,12,13,10,11,11,12,10,11,11,12,11,11,12,12,11,12,12,13,11,12,11,12,11,12,12,13,12,12,12,13,12,13,13,14,10,11,11,12,11,12,12,13,11,11,12,12,11,12,12,13,11,12,11,12,12,13,12,13,12,12,12,13,12,13,13,14,11,12,12,13,11,12,12,13,12,12,13,13,12,13,13,14,12,13,12,13,12,13,13,14,13,13,13,14,13,14,14,15"
def tree8192_4 : PotentialTree 6 :=
  potential_tree% 6 "12,12,12,13,12,13,13,14,12,12,13,13,13,13,14,14,13,13,13,14,13,14,14,15,13,13,14,14,14,14,15,15,12,13,13,14,12,13,13,14,13,13,14,14,13,14,14,15,13,13,13,14,13,14,14,15,14,14,14,15,14,15,15,15"
def tree8192_5 : PotentialTree 6 :=
  potential_tree% 6 "14,14,14,15,14,15,15,16,14,14,15,15,15,15,16,16,14,15,14,15,15,16,15,16,15,15,15,16,15,16,16,17,15,15,15,16,15,16,16,17,15,15,16,16,16,16,17,17,15,16,15,16,16,17,16,17,16,16,16,17,16,17,17,18"
def tree8192_6 : PotentialTree 5 :=
  potential_tree% 5 "15,16,16,17,15,16,16,17,16,17,17,18,16,17,17,18,16,17,16,17,16,17,17,18,17,17,17,18,17,18,18,19"
def tree8192_7 : PotentialTree 4 :=
  potential_tree% 4 "17,17,18,18,17,18,18,19,17,17,18,18,18,18,19,19"
def tree8192_8 : PotentialTree 4 :=
  potential_tree% 4 "18,18,18,19,19,19,19,20,19,19,19,20,20,20,20,21"
def tree8192_9 : PotentialTree 3 :=
  potential_tree% 3 "19,20,20,21,19,20,20,21"
def tree8192_10 : PotentialTree 2 :=
  potential_tree% 2 "20,20,21,21"
def tree8192_11 : PotentialTree 2 :=
  potential_tree% 2 "20,21,21,22"
def tree8192_12 : PotentialTree 1 :=
  potential_tree% 1 "21,21"
def tree8192_13 : PotentialTree 1 :=
  potential_tree% 1 "21,22"
def trees8192 : (a : ℕ) → PotentialTree (h8192 a)
  | 0 => tree8192_0
  | 1 => tree8192_1
  | 2 => tree8192_2
  | 3 => tree8192_3
  | 4 => tree8192_4
  | 5 => tree8192_5
  | 6 => tree8192_6
  | 7 => tree8192_7
  | 8 => tree8192_8
  | 9 => tree8192_9
  | 10 => tree8192_10
  | 11 => tree8192_11
  | 12 => tree8192_12
  | 13 => tree8192_13
  | _+14 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_8192 : G1At 8192 := by
  have hh : ∀ a : Fin 14, h8192 a.val = colSize 8192 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 14,
      8192 / 2^a.val < 3^(h8192 a.val) ∧ (h8192 a.val = 0 ∨ 3^(h8192 a.val-1) ≤ 8192 / 2^a.val)) a)).symm
  have hg : g 8192 = 21 := by decide +kernel
  have cert : ColumnLowerCertificate 14 h8192 21 :=
    { potential := fun a s => (trees8192 a).eval s
      initial := tree_initial_sound tree8192_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree8192_0 tree8192_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree8192_1 tree8192_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree8192_2 tree8192_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree8192_3 tree8192_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree8192_4 tree8192_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree8192_5 tree8192_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree8192_6 tree8192_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree8192_7 tree8192_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree8192_8 tree8192_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree8192_9 tree8192_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree8192_10 tree8192_11 (by decide +kernel) (by decide +kernel)
      | 11, _ => tree_step_sound tree8192_11 tree8192_12 (by decide +kernel) (by decide +kernel)
      | 12, _ => tree_step_sound tree8192_12 tree8192_13 (by decide +kernel) (by decide +kernel)
      | _+13, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree8192_13 (by decide +kernel) }
  apply certificate_g1 (height := h8192) (w := 14) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 8748 =====
namespace Erdos168G1.BaseData
def h8748 : ℕ → ℕ
  | 0 => 9
  | 1 => 8
  | 2 => 8
  | 3 => 7
  | 4 => 6
  | 5 => 6
  | 6 => 5
  | 7 => 4
  | 8 => 4
  | 9 => 3
  | 10 => 2
  | 11 => 2
  | 12 => 1
  | 13 => 1
  | _ => 0
def tree8748_0 : PotentialTree 9 :=
  potential_tree% 9 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,5,6,6,7,6,7,7,8,6,7,7,8,7,8,8,9"
def tree8748_1 : PotentialTree 8 :=
  potential_tree% 8 "4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8"
def tree8748_2 : PotentialTree 8 :=
  potential_tree% 8 "8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,10,10,10,11,10,10,10,11,10,11,11,11,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,10,10,10,11,10,10,10,11,10,11,11,11,9,9,9,10,9,10,10,10,10,10,10,11,10,11,11,11,10,10,10,11,10,11,11,11,10,10,11,11,11,11,11,12,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,10,10,10,11,10,11,11,11,10,10,11,11,11,11,11,12,10,10,10,11,10,11,11,11,10,10,11,11,11,11,11,12,10,10,10,11,11,11,11,12,11,11,11,12,11,12,12,12"
def tree8748_3 : PotentialTree 7 :=
  potential_tree% 7 "10,10,10,11,10,11,11,12,11,11,11,12,11,12,12,13,10,11,10,11,11,12,11,12,11,11,11,12,11,12,12,13,11,11,11,12,11,12,12,13,12,12,12,13,12,13,13,14,11,12,11,12,12,13,12,13,12,12,12,13,12,13,13,14,10,11,11,12,11,12,12,13,11,11,12,12,11,12,12,13,11,12,11,12,12,13,12,13,12,12,12,13,12,13,13,14,11,12,12,13,11,12,12,13,12,12,13,13,12,13,13,14,12,13,12,13,12,13,13,14,13,13,13,14,13,14,14,15"
def tree8748_4 : PotentialTree 6 :=
  potential_tree% 6 "12,13,13,14,12,13,13,14,13,13,14,14,13,14,14,15,13,13,13,14,13,14,14,15,14,14,14,15,14,15,15,15,12,13,13,14,12,13,13,14,13,14,14,15,13,14,14,15,13,14,14,15,13,14,14,15,14,14,15,15,14,15,15,16"
def tree8748_5 : PotentialTree 6 :=
  potential_tree% 6 "14,14,15,15,14,15,15,16,14,14,15,15,15,15,16,16,15,15,15,16,15,16,16,17,15,15,16,16,16,16,17,17,15,15,16,16,15,16,16,17,15,15,16,16,16,16,17,17,16,16,16,17,16,17,17,18,16,16,17,17,17,17,18,18"
def tree8748_6 : PotentialTree 5 :=
  potential_tree% 5 "16,16,16,17,16,17,17,18,17,17,17,18,17,18,18,19,16,17,16,17,17,18,17,18,17,17,17,18,18,18,18,19"
def tree8748_7 : PotentialTree 4 :=
  potential_tree% 4 "17,18,18,19,17,18,18,19,18,18,19,19,18,19,19,20"
def tree8748_8 : PotentialTree 4 :=
  potential_tree% 4 "18,18,19,19,19,19,20,20,19,19,20,20,20,20,21,21"
def tree8748_9 : PotentialTree 3 :=
  potential_tree% 3 "19,20,20,21,20,21,20,21"
def tree8748_10 : PotentialTree 2 :=
  potential_tree% 2 "20,21,21,21"
def tree8748_11 : PotentialTree 2 :=
  potential_tree% 2 "21,21,22,22"
def tree8748_12 : PotentialTree 1 :=
  potential_tree% 1 "21,22"
def tree8748_13 : PotentialTree 1 :=
  potential_tree% 1 "21,22"
def trees8748 : (a : ℕ) → PotentialTree (h8748 a)
  | 0 => tree8748_0
  | 1 => tree8748_1
  | 2 => tree8748_2
  | 3 => tree8748_3
  | 4 => tree8748_4
  | 5 => tree8748_5
  | 6 => tree8748_6
  | 7 => tree8748_7
  | 8 => tree8748_8
  | 9 => tree8748_9
  | 10 => tree8748_10
  | 11 => tree8748_11
  | 12 => tree8748_12
  | 13 => tree8748_13
  | _+14 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_8748 : G1At 8748 := by
  have hh : ∀ a : Fin 14, h8748 a.val = colSize 8748 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 14,
      8748 / 2^a.val < 3^(h8748 a.val) ∧ (h8748 a.val = 0 ∨ 3^(h8748 a.val-1) ≤ 8748 / 2^a.val)) a)).symm
  have hg : g 8748 = 21 := by decide +kernel
  have cert : ColumnLowerCertificate 14 h8748 21 :=
    { potential := fun a s => (trees8748 a).eval s
      initial := tree_initial_sound tree8748_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree8748_0 tree8748_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree8748_1 tree8748_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree8748_2 tree8748_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree8748_3 tree8748_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree8748_4 tree8748_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree8748_5 tree8748_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree8748_6 tree8748_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree8748_7 tree8748_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree8748_8 tree8748_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree8748_9 tree8748_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree8748_10 tree8748_11 (by decide +kernel) (by decide +kernel)
      | 11, _ => tree_step_sound tree8748_11 tree8748_12 (by decide +kernel) (by decide +kernel)
      | 12, _ => tree_step_sound tree8748_12 tree8748_13 (by decide +kernel) (by decide +kernel)
      | _+13, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree8748_13 (by decide +kernel) }
  apply certificate_g1 (height := h8748) (w := 14) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 9216 =====
namespace Erdos168G1.BaseData
def h9216 : ℕ → ℕ
  | 0 => 9
  | 1 => 8
  | 2 => 8
  | 3 => 7
  | 4 => 6
  | 5 => 6
  | 6 => 5
  | 7 => 4
  | 8 => 4
  | 9 => 3
  | 10 => 3
  | 11 => 2
  | 12 => 1
  | 13 => 1
  | _ => 0
def tree9216_0 : PotentialTree 9 :=
  potential_tree% 9 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,5,6,6,7,6,7,7,8,6,7,7,8,7,8,8,9"
def tree9216_1 : PotentialTree 8 :=
  potential_tree% 8 "4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8"
def tree9216_2 : PotentialTree 8 :=
  potential_tree% 8 "8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,10,10,10,11,10,10,10,11,10,11,11,11,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,10,10,10,11,10,10,10,11,10,11,11,11,9,9,9,10,9,10,10,10,10,10,10,11,10,11,11,11,10,10,10,11,10,11,11,11,10,10,11,11,11,11,11,12,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,10,10,10,11,10,11,11,11,10,10,11,11,11,11,11,12,10,10,10,11,10,11,11,11,10,10,11,11,11,11,11,12,10,10,10,11,11,11,11,12,11,11,11,12,11,12,12,12"
def tree9216_3 : PotentialTree 7 :=
  potential_tree% 7 "10,10,10,11,10,11,11,12,11,11,11,12,11,12,12,13,10,11,10,11,11,12,11,12,11,11,11,12,11,12,12,13,11,11,11,12,11,12,12,13,12,12,12,13,12,13,13,14,11,12,11,12,12,13,12,13,12,12,12,13,12,13,13,14,10,11,11,12,11,12,12,13,11,11,12,12,11,12,12,13,11,12,11,12,12,13,12,13,12,12,12,13,12,13,13,14,11,12,12,13,11,12,12,13,12,12,13,13,12,13,13,14,12,13,12,13,12,13,13,14,13,13,13,14,13,14,14,15"
def tree9216_4 : PotentialTree 6 :=
  potential_tree% 6 "12,13,13,14,12,13,13,14,13,13,14,14,13,14,14,15,13,13,13,14,13,14,14,15,14,14,14,15,14,15,15,15,12,13,13,14,12,13,13,14,13,14,14,15,13,14,14,15,13,14,14,15,13,14,14,15,14,14,15,15,14,15,15,16"
def tree9216_5 : PotentialTree 6 :=
  potential_tree% 6 "14,14,15,15,14,15,15,16,14,14,15,15,15,15,16,16,15,15,15,16,15,16,16,17,15,15,16,16,16,16,17,17,15,15,16,16,15,16,16,17,15,15,16,16,16,16,17,17,16,16,16,17,16,17,17,18,16,16,17,17,17,17,18,18"
def tree9216_6 : PotentialTree 5 :=
  potential_tree% 5 "16,16,16,17,16,17,17,18,17,17,17,18,17,18,18,19,16,17,16,17,17,18,17,18,17,17,17,18,18,18,18,19"
def tree9216_7 : PotentialTree 4 :=
  potential_tree% 4 "17,18,18,19,17,18,18,19,18,18,19,19,18,19,19,20"
def tree9216_8 : PotentialTree 4 :=
  potential_tree% 4 "18,18,19,19,19,19,20,20,19,19,20,20,20,20,21,21"
def tree9216_9 : PotentialTree 3 :=
  potential_tree% 3 "19,20,20,21,20,21,20,21"
def tree9216_10 : PotentialTree 3 :=
  potential_tree% 3 "20,21,21,21,21,22,22,22"
def tree9216_11 : PotentialTree 2 :=
  potential_tree% 2 "21,22,22,22"
def tree9216_12 : PotentialTree 1 :=
  potential_tree% 1 "22,22"
def tree9216_13 : PotentialTree 1 :=
  potential_tree% 1 "22,23"
def trees9216 : (a : ℕ) → PotentialTree (h9216 a)
  | 0 => tree9216_0
  | 1 => tree9216_1
  | 2 => tree9216_2
  | 3 => tree9216_3
  | 4 => tree9216_4
  | 5 => tree9216_5
  | 6 => tree9216_6
  | 7 => tree9216_7
  | 8 => tree9216_8
  | 9 => tree9216_9
  | 10 => tree9216_10
  | 11 => tree9216_11
  | 12 => tree9216_12
  | 13 => tree9216_13
  | _+14 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_9216 : G1At 9216 := by
  have hh : ∀ a : Fin 14, h9216 a.val = colSize 9216 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 14,
      9216 / 2^a.val < 3^(h9216 a.val) ∧ (h9216 a.val = 0 ∨ 3^(h9216 a.val-1) ≤ 9216 / 2^a.val)) a)).symm
  have hg : g 9216 = 22 := by decide +kernel
  have cert : ColumnLowerCertificate 14 h9216 22 :=
    { potential := fun a s => (trees9216 a).eval s
      initial := tree_initial_sound tree9216_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree9216_0 tree9216_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree9216_1 tree9216_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree9216_2 tree9216_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree9216_3 tree9216_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree9216_4 tree9216_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree9216_5 tree9216_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree9216_6 tree9216_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree9216_7 tree9216_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree9216_8 tree9216_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree9216_9 tree9216_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree9216_10 tree9216_11 (by decide +kernel) (by decide +kernel)
      | 11, _ => tree_step_sound tree9216_11 tree9216_12 (by decide +kernel) (by decide +kernel)
      | 12, _ => tree_step_sound tree9216_12 tree9216_13 (by decide +kernel) (by decide +kernel)
      | _+13, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree9216_13 (by decide +kernel) }
  apply certificate_g1 (height := h9216) (w := 14) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 10368 =====
namespace Erdos168G1.BaseData
def h10368 : ℕ → ℕ
  | 0 => 9
  | 1 => 8
  | 2 => 8
  | 3 => 7
  | 4 => 6
  | 5 => 6
  | 6 => 5
  | 7 => 5
  | 8 => 4
  | 9 => 3
  | 10 => 3
  | 11 => 2
  | 12 => 1
  | 13 => 1
  | _ => 0
def tree10368_0 : PotentialTree 9 :=
  potential_tree% 9 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,5,6,6,7,6,7,7,8,6,7,7,8,7,8,8,9"
def tree10368_1 : PotentialTree 8 :=
  potential_tree% 8 "4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8"
def tree10368_2 : PotentialTree 8 :=
  potential_tree% 8 "8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,10,10,10,11,10,10,10,11,10,11,11,11,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,10,10,10,11,10,10,10,11,10,11,11,11,9,9,9,10,9,10,10,10,10,10,10,11,10,11,11,11,10,10,10,11,10,11,11,11,10,10,11,11,11,11,11,12,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,10,10,10,11,10,11,11,11,10,10,11,11,11,11,11,12,10,10,10,11,10,11,11,11,10,10,11,11,11,11,11,12,10,10,10,11,11,11,11,12,11,11,11,12,11,12,12,12"
def tree10368_3 : PotentialTree 7 :=
  potential_tree% 7 "10,10,10,11,10,11,11,12,11,11,11,12,11,12,12,13,10,11,10,11,11,12,11,12,11,11,11,12,11,12,12,13,11,11,11,12,11,12,12,13,12,12,12,13,12,13,13,14,11,12,11,12,12,13,12,13,12,12,12,13,12,13,13,14,10,11,11,12,11,12,12,13,11,11,12,12,11,12,12,13,11,12,11,12,12,13,12,13,12,12,12,13,12,13,13,14,11,12,12,13,11,12,12,13,12,12,13,13,12,13,13,14,12,13,12,13,12,13,13,14,13,13,13,14,13,14,14,15"
def tree10368_4 : PotentialTree 6 :=
  potential_tree% 6 "12,13,13,14,12,13,13,14,13,13,14,14,13,14,14,15,13,13,13,14,13,14,14,15,14,14,14,15,14,15,15,15,12,13,13,14,12,13,13,14,13,14,14,15,13,14,14,15,13,14,14,15,13,14,14,15,14,14,15,15,14,15,15,16"
def tree10368_5 : PotentialTree 6 :=
  potential_tree% 6 "14,14,15,15,14,15,15,16,14,14,15,15,15,15,16,16,15,15,15,16,15,16,16,17,15,15,16,16,16,16,17,17,15,15,16,16,15,16,16,17,15,15,16,16,16,16,17,17,16,16,16,17,16,17,17,18,16,16,17,17,17,17,18,18"
def tree10368_6 : PotentialTree 5 :=
  potential_tree% 5 "16,16,16,17,16,17,17,18,17,17,17,18,17,18,18,19,16,17,16,17,17,18,17,18,17,17,17,18,18,18,18,19"
def tree10368_7 : PotentialTree 5 :=
  potential_tree% 5 "17,18,18,19,17,18,18,19,18,18,19,19,18,19,19,20,18,19,19,20,18,19,19,20,19,19,20,20,19,20,20,21"
def tree10368_8 : PotentialTree 4 :=
  potential_tree% 4 "19,19,19,20,20,20,20,21,19,19,20,20,20,20,21,21"
def tree10368_9 : PotentialTree 3 :=
  potential_tree% 3 "20,21,20,21,20,21,21,22"
def tree10368_10 : PotentialTree 3 :=
  potential_tree% 3 "20,21,21,22,21,22,22,23"
def tree10368_11 : PotentialTree 2 :=
  potential_tree% 2 "21,22,22,22"
def tree10368_12 : PotentialTree 1 :=
  potential_tree% 1 "22,22"
def tree10368_13 : PotentialTree 1 :=
  potential_tree% 1 "22,23"
def trees10368 : (a : ℕ) → PotentialTree (h10368 a)
  | 0 => tree10368_0
  | 1 => tree10368_1
  | 2 => tree10368_2
  | 3 => tree10368_3
  | 4 => tree10368_4
  | 5 => tree10368_5
  | 6 => tree10368_6
  | 7 => tree10368_7
  | 8 => tree10368_8
  | 9 => tree10368_9
  | 10 => tree10368_10
  | 11 => tree10368_11
  | 12 => tree10368_12
  | 13 => tree10368_13
  | _+14 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_10368 : G1At 10368 := by
  have hh : ∀ a : Fin 14, h10368 a.val = colSize 10368 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 14,
      10368 / 2^a.val < 3^(h10368 a.val) ∧ (h10368 a.val = 0 ∨ 3^(h10368 a.val-1) ≤ 10368 / 2^a.val)) a)).symm
  have hg : g 10368 = 22 := by decide +kernel
  have cert : ColumnLowerCertificate 14 h10368 22 :=
    { potential := fun a s => (trees10368 a).eval s
      initial := tree_initial_sound tree10368_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree10368_0 tree10368_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree10368_1 tree10368_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree10368_2 tree10368_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree10368_3 tree10368_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree10368_4 tree10368_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree10368_5 tree10368_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree10368_6 tree10368_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree10368_7 tree10368_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree10368_8 tree10368_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree10368_9 tree10368_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree10368_10 tree10368_11 (by decide +kernel) (by decide +kernel)
      | 11, _ => tree_step_sound tree10368_11 tree10368_12 (by decide +kernel) (by decide +kernel)
      | 12, _ => tree_step_sound tree10368_12 tree10368_13 (by decide +kernel) (by decide +kernel)
      | _+13, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree10368_13 (by decide +kernel) }
  apply certificate_g1 (height := h10368) (w := 14) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 11664 =====
namespace Erdos168G1.BaseData
def h11664 : ℕ → ℕ
  | 0 => 9
  | 1 => 8
  | 2 => 8
  | 3 => 7
  | 4 => 7
  | 5 => 6
  | 6 => 5
  | 7 => 5
  | 8 => 4
  | 9 => 3
  | 10 => 3
  | 11 => 2
  | 12 => 1
  | 13 => 1
  | _ => 0
def tree11664_0 : PotentialTree 9 :=
  potential_tree% 9 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,5,6,6,7,6,7,7,8,6,7,7,8,7,8,8,9"
def tree11664_1 : PotentialTree 8 :=
  potential_tree% 8 "4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8"
def tree11664_2 : PotentialTree 8 :=
  potential_tree% 8 "8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,10,10,10,11,10,10,10,11,10,11,11,11,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,10,10,10,11,10,10,10,11,10,11,11,11,9,9,9,10,9,10,10,10,10,10,10,11,10,11,11,11,10,10,10,11,10,11,11,11,10,10,11,11,11,11,11,12,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,10,10,10,11,10,11,11,11,10,10,11,11,11,11,11,12,10,10,10,11,10,11,11,11,10,10,11,11,11,11,11,12,10,10,10,11,11,11,11,12,11,11,11,12,11,12,12,12"
def tree11664_3 : PotentialTree 7 :=
  potential_tree% 7 "10,10,10,11,10,11,11,12,11,11,11,12,11,12,12,13,10,11,10,11,11,12,11,12,11,11,11,12,11,12,12,13,11,11,11,12,11,12,12,13,12,12,12,13,12,13,13,14,11,12,11,12,12,13,12,13,12,12,12,13,12,13,13,14,10,11,11,12,11,12,12,13,11,11,12,12,11,12,12,13,11,12,11,12,12,13,12,13,12,12,12,13,12,13,13,14,11,12,12,13,11,12,12,13,12,12,13,13,12,13,13,14,12,13,12,13,12,13,13,14,13,13,13,14,13,14,14,15"
def tree11664_4 : PotentialTree 7 :=
  potential_tree% 7 "12,13,13,14,12,13,13,14,13,13,14,14,13,14,14,15,13,13,13,14,13,14,14,15,14,14,14,15,14,15,15,15,12,13,13,14,12,13,13,14,13,14,14,15,13,14,14,15,13,14,14,15,13,14,14,15,14,14,15,15,14,15,15,16,13,14,14,15,13,14,14,15,14,14,15,15,14,15,15,16,14,14,14,15,14,15,15,16,15,15,15,16,15,16,16,16,13,14,14,15,13,14,14,15,14,15,15,16,14,15,15,16,14,15,15,16,14,15,15,16,15,15,16,16,15,16,16,17"
def tree11664_5 : PotentialTree 6 :=
  potential_tree% 6 "14,14,15,15,15,15,16,16,14,14,15,15,15,15,16,16,15,15,16,16,16,16,17,17,15,15,16,16,16,16,17,17,15,15,16,16,15,16,16,17,15,15,16,16,16,16,17,17,16,16,16,17,16,17,17,18,16,16,17,17,17,17,18,18"
def tree11664_6 : PotentialTree 5 :=
  potential_tree% 5 "16,17,16,17,17,18,17,18,17,17,17,18,18,18,18,19,16,17,16,17,17,18,17,18,17,18,17,18,18,19,18,19"
def tree11664_7 : PotentialTree 5 :=
  potential_tree% 5 "17,18,18,19,17,18,18,19,18,19,19,20,18,19,19,20,18,19,19,20,18,19,19,20,19,20,20,21,19,20,20,21"
def tree11664_8 : PotentialTree 4 :=
  potential_tree% 4 "19,19,20,20,20,20,21,21,19,19,20,20,20,20,21,21"
def tree11664_9 : PotentialTree 3 :=
  potential_tree% 3 "20,21,20,21,21,22,21,22"
def tree11664_10 : PotentialTree 3 :=
  potential_tree% 3 "20,21,21,22,21,22,22,23"
def tree11664_11 : PotentialTree 2 :=
  potential_tree% 2 "21,22,22,22"
def tree11664_12 : PotentialTree 1 :=
  potential_tree% 1 "22,22"
def tree11664_13 : PotentialTree 1 :=
  potential_tree% 1 "22,23"
def trees11664 : (a : ℕ) → PotentialTree (h11664 a)
  | 0 => tree11664_0
  | 1 => tree11664_1
  | 2 => tree11664_2
  | 3 => tree11664_3
  | 4 => tree11664_4
  | 5 => tree11664_5
  | 6 => tree11664_6
  | 7 => tree11664_7
  | 8 => tree11664_8
  | 9 => tree11664_9
  | 10 => tree11664_10
  | 11 => tree11664_11
  | 12 => tree11664_12
  | 13 => tree11664_13
  | _+14 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_11664 : G1At 11664 := by
  have hh : ∀ a : Fin 14, h11664 a.val = colSize 11664 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 14,
      11664 / 2^a.val < 3^(h11664 a.val) ∧ (h11664 a.val = 0 ∨ 3^(h11664 a.val-1) ≤ 11664 / 2^a.val)) a)).symm
  have hg : g 11664 = 22 := by decide +kernel
  have cert : ColumnLowerCertificate 14 h11664 22 :=
    { potential := fun a s => (trees11664 a).eval s
      initial := tree_initial_sound tree11664_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree11664_0 tree11664_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree11664_1 tree11664_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree11664_2 tree11664_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree11664_3 tree11664_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree11664_4 tree11664_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree11664_5 tree11664_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree11664_6 tree11664_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree11664_7 tree11664_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree11664_8 tree11664_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree11664_9 tree11664_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree11664_10 tree11664_11 (by decide +kernel) (by decide +kernel)
      | 11, _ => tree_step_sound tree11664_11 tree11664_12 (by decide +kernel) (by decide +kernel)
      | 12, _ => tree_step_sound tree11664_12 tree11664_13 (by decide +kernel) (by decide +kernel)
      | _+13, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree11664_13 (by decide +kernel) }
  apply certificate_g1 (height := h11664) (w := 14) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases

-- ===== cutoff 12288 =====
namespace Erdos168G1.BaseData
def h12288 : ℕ → ℕ
  | 0 => 9
  | 1 => 8
  | 2 => 8
  | 3 => 7
  | 4 => 7
  | 5 => 6
  | 6 => 5
  | 7 => 5
  | 8 => 4
  | 9 => 3
  | 10 => 3
  | 11 => 2
  | 12 => 2
  | 13 => 1
  | _ => 0
def tree12288_0 : PotentialTree 9 :=
  potential_tree% 9 "0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,1,2,2,3,2,3,3,4,2,3,3,4,3,4,4,5,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,2,3,3,4,3,4,4,5,3,4,4,5,4,5,5,6,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,3,4,4,5,4,5,5,6,4,5,5,6,5,6,6,7,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,4,5,5,6,5,6,6,7,5,6,6,7,6,7,7,8,5,6,6,7,6,7,7,8,6,7,7,8,7,8,8,9"
def tree12288_1 : PotentialTree 8 :=
  potential_tree% 8 "4,5,5,5,5,6,6,6,5,5,6,6,5,6,6,6,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,5,6,6,5,6,6,6,6,6,7,7,6,7,7,7,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,5,6,6,6,6,7,7,7,6,6,7,7,6,7,7,7,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8,6,6,7,7,6,7,7,7,7,7,8,8,7,8,8,8,6,7,7,7,7,8,8,8,7,7,8,8,7,8,8,8"
def tree12288_2 : PotentialTree 8 :=
  potential_tree% 8 "8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,8,8,8,9,9,9,9,10,9,9,9,10,9,10,10,10,8,8,8,9,8,9,9,9,9,9,9,10,9,10,10,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,8,8,8,9,8,9,9,9,8,8,9,9,9,9,9,10,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,10,10,10,11,10,10,10,11,10,11,11,11,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,9,9,9,10,10,10,10,11,10,10,10,11,10,11,11,11,9,9,9,10,9,10,10,10,10,10,10,11,10,11,11,11,10,10,10,11,10,11,11,11,10,10,11,11,11,11,11,12,9,9,9,10,9,10,10,10,9,9,10,10,10,10,10,11,10,10,10,11,10,11,11,11,10,10,11,11,11,11,11,12,10,10,10,11,10,11,11,11,10,10,11,11,11,11,11,12,10,10,10,11,11,11,11,12,11,11,11,12,11,12,12,12"
def tree12288_3 : PotentialTree 7 :=
  potential_tree% 7 "10,10,10,11,10,11,11,12,11,11,11,12,11,12,12,13,10,11,10,11,11,12,11,12,11,11,11,12,11,12,12,13,11,11,11,12,11,12,12,13,12,12,12,13,12,13,13,14,11,12,11,12,12,13,12,13,12,12,12,13,12,13,13,14,10,11,11,12,11,12,12,13,11,11,12,12,11,12,12,13,11,12,11,12,12,13,12,13,12,12,12,13,12,13,13,14,11,12,12,13,11,12,12,13,12,12,13,13,12,13,13,14,12,13,12,13,12,13,13,14,13,13,13,14,13,14,14,15"
def tree12288_4 : PotentialTree 7 :=
  potential_tree% 7 "12,13,13,14,12,13,13,14,13,13,14,14,13,14,14,15,13,13,13,14,13,14,14,15,14,14,14,15,14,15,15,15,12,13,13,14,12,13,13,14,13,14,14,15,13,14,14,15,13,14,14,15,13,14,14,15,14,14,15,15,14,15,15,16,13,14,14,15,13,14,14,15,14,14,15,15,14,15,15,16,14,14,14,15,14,15,15,16,15,15,15,16,15,16,16,16,13,14,14,15,13,14,14,15,14,15,15,16,14,15,15,16,14,15,15,16,14,15,15,16,15,15,16,16,15,16,16,17"
def tree12288_5 : PotentialTree 6 :=
  potential_tree% 6 "14,14,15,15,15,15,16,16,14,14,15,15,15,15,16,16,15,15,16,16,16,16,17,17,15,15,16,16,16,16,17,17,15,15,16,16,15,16,16,17,15,15,16,16,16,16,17,17,16,16,16,17,16,17,17,18,16,16,17,17,17,17,18,18"
def tree12288_6 : PotentialTree 5 :=
  potential_tree% 5 "16,17,16,17,17,18,17,18,17,17,17,18,18,18,18,19,16,17,16,17,17,18,17,18,17,18,17,18,18,19,18,19"
def tree12288_7 : PotentialTree 5 :=
  potential_tree% 5 "17,18,18,19,17,18,18,19,18,19,19,20,18,19,19,20,18,19,19,20,18,19,19,20,19,20,20,21,19,20,20,21"
def tree12288_8 : PotentialTree 4 :=
  potential_tree% 4 "19,19,20,20,20,20,21,21,19,19,20,20,20,20,21,21"
def tree12288_9 : PotentialTree 3 :=
  potential_tree% 3 "20,21,20,21,21,22,21,22"
def tree12288_10 : PotentialTree 3 :=
  potential_tree% 3 "20,21,21,22,21,22,22,23"
def tree12288_11 : PotentialTree 2 :=
  potential_tree% 2 "21,22,22,22"
def tree12288_12 : PotentialTree 2 :=
  potential_tree% 2 "22,22,23,23"
def tree12288_13 : PotentialTree 1 :=
  potential_tree% 1 "22,23"
def trees12288 : (a : ℕ) → PotentialTree (h12288 a)
  | 0 => tree12288_0
  | 1 => tree12288_1
  | 2 => tree12288_2
  | 3 => tree12288_3
  | 4 => tree12288_4
  | 5 => tree12288_5
  | 6 => tree12288_6
  | 7 => tree12288_7
  | 8 => tree12288_8
  | 9 => tree12288_9
  | 10 => tree12288_10
  | 11 => tree12288_11
  | 12 => tree12288_12
  | 13 => tree12288_13
  | _+14 => .leaf 0
end Erdos168G1.BaseData
namespace Erdos168G1.BaseCases
open BaseData
theorem g1_12288 : G1At 12288 := by
  have hh : ∀ a : Fin 14, h12288 a.val = colSize 12288 a.val := fun a =>
    (colSize_eq_of_bounds ((by decide +kernel : ∀ a : Fin 14,
      12288 / 2^a.val < 3^(h12288 a.val) ∧ (h12288 a.val = 0 ∨ 3^(h12288 a.val-1) ≤ 12288 / 2^a.val)) a)).symm
  have hg : g 12288 = 22 := by decide +kernel
  have cert : ColumnLowerCertificate 14 h12288 22 :=
    { potential := fun a s => (trees12288 a).eval s
      initial := tree_initial_sound tree12288_0 (by decide +kernel)
      step := fun a ha => (match a, ha with
      | 0, _ => tree_step_sound tree12288_0 tree12288_1 (by decide +kernel) (by decide +kernel)
      | 1, _ => tree_step_sound tree12288_1 tree12288_2 (by decide +kernel) (by decide +kernel)
      | 2, _ => tree_step_sound tree12288_2 tree12288_3 (by decide +kernel) (by decide +kernel)
      | 3, _ => tree_step_sound tree12288_3 tree12288_4 (by decide +kernel) (by decide +kernel)
      | 4, _ => tree_step_sound tree12288_4 tree12288_5 (by decide +kernel) (by decide +kernel)
      | 5, _ => tree_step_sound tree12288_5 tree12288_6 (by decide +kernel) (by decide +kernel)
      | 6, _ => tree_step_sound tree12288_6 tree12288_7 (by decide +kernel) (by decide +kernel)
      | 7, _ => tree_step_sound tree12288_7 tree12288_8 (by decide +kernel) (by decide +kernel)
      | 8, _ => tree_step_sound tree12288_8 tree12288_9 (by decide +kernel) (by decide +kernel)
      | 9, _ => tree_step_sound tree12288_9 tree12288_10 (by decide +kernel) (by decide +kernel)
      | 10, _ => tree_step_sound tree12288_10 tree12288_11 (by decide +kernel) (by decide +kernel)
      | 11, _ => tree_step_sound tree12288_11 tree12288_12 (by decide +kernel) (by decide +kernel)
      | 12, _ => tree_step_sound tree12288_12 tree12288_13 (by decide +kernel) (by decide +kernel)
      | _+13, ha => absurd ha (by omega))
      terminal := tree_terminal_sound tree12288_13 (by decide +kernel) }
  apply certificate_g1 (height := h12288) (w := 14) (by decide +kernel) hh
  simpa only [hg] using cert
end Erdos168G1.BaseCases
