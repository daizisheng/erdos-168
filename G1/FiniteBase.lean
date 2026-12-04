import G1.BaseCases.N256
import G1.BaseCases.N288
import G1.BaseCases.N324
import G1.BaseCases.N384
import G1.BaseCases.N432
import G1.BaseCases.N486
import G1.BaseCases.N512
import G1.BaseCases.N576
import G1.BaseCases.N648
import G1.BaseCases.N729
import G1.BaseCases.N768
import G1.BaseCases.N864
import G1.BaseCases.N972
import G1.BaseCases.N1024
import G1.BaseCases.N1152
import G1.BaseCases.N1296
import G1.BaseCases.N1458
import G1.BaseCases.N1536
import G1.BaseCases.N1728
import G1.BaseCases.N1944
import G1.BaseCases.N2048
import G1.BaseCases.N2187
import G1.BaseCases.N2304
import G1.BaseCases.N2592
import G1.BaseCases.N2916
import G1.BaseCases.N3072
import G1.BaseCases.N3456
import G1.BaseCases.N3888
import G1.BaseCases.N4096
import G1.BaseCases.N4374
import G1.BaseCases.N4608
import G1.BaseCases.N5184
import G1.BaseCases.N5832
import G1.BaseCases.N6144
import G1.BaseCases.N6561
import G1.BaseCases.N6912
import G1.BaseCases.N7776
import G1.BaseCases.N8192
import G1.BaseCases.N8748
import G1.BaseCases.N9216
import G1.BaseCases.N10368
import G1.BaseCases.N11664
import G1.BaseCases.N12288
import G1.BaseCases.N13122
import G1.BaseCases.N13824
import G1.BaseCases.N15552
import G1.BaseCases.N16384
import G1.BaseCases.N17496
import G1.BaseCases.N18432
import G1.BaseCases.N19683
import G1.BaseCases.N20736
import G1.BaseCases.N23328
import G1.BaseCases.N24576
import G1.BaseCases.N26244
import G1.BaseCases.N27648
import G1.BaseCases.N31104
import G1.BaseCases.N32768
import G1.BaseCases.N34992
import G1.BaseCases.N36864
import G1.BaseCases.N39366
import G1.BaseCases.N41472
import G1.BaseCases.N46656
import G1.BaseCases.N49152
import G1.BaseCases.N52488
import G1.BaseCases.N55296
import G1.Thresholds
namespace Erdos168G1
open BaseCases
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
def baseThresholds : List ℕ := [256,288,324,384,432,486,512,576,648,729,768,864,972,1024,1152,1296,1458,1536,1728,1944,2048,2187,2304,2592,2916,3072,3456,3888,4096,4374,4608,5184,5832,6144,6561,6912,7776,8192,8748,9216,10368,11664,12288,13122,13824,15552,16384,17496,18432,19683,20736,23328,24576,26244,27648,31104,32768,34992,36864,39366,41472,46656,49152,52488,55296]
theorem base_seeds : ∀ n ∈ baseThresholds, G1At n := by
  intro n hn
  simp only [baseThresholds,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g1_256
  · exact g1_288
  · exact g1_324
  · exact g1_384
  · exact g1_432
  · exact g1_486
  · exact g1_512
  · exact g1_576
  · exact g1_648
  · exact g1_729
  · exact g1_768
  · exact g1_864
  · exact g1_972
  · exact g1_1024
  · exact g1_1152
  · exact g1_1296
  · exact g1_1458
  · exact g1_1536
  · exact g1_1728
  · exact g1_1944
  · exact g1_2048
  · exact g1_2187
  · exact g1_2304
  · exact g1_2592
  · exact g1_2916
  · exact g1_3072
  · exact g1_3456
  · exact g1_3888
  · exact g1_4096
  · exact g1_4374
  · exact g1_4608
  · exact g1_5184
  · exact g1_5832
  · exact g1_6144
  · exact g1_6561
  · exact g1_6912
  · exact g1_7776
  · exact g1_8192
  · exact g1_8748
  · exact g1_9216
  · exact g1_10368
  · exact g1_11664
  · exact g1_12288
  · exact g1_13122
  · exact g1_13824
  · exact g1_15552
  · exact g1_16384
  · exact g1_17496
  · exact g1_18432
  · exact g1_19683
  · exact g1_20736
  · exact g1_23328
  · exact g1_24576
  · exact g1_26244
  · exact g1_27648
  · exact g1_31104
  · exact g1_32768
  · exact g1_34992
  · exact g1_36864
  · exact g1_39366
  · exact g1_41472
  · exact g1_46656
  · exact g1_49152
  · exact g1_52488
  · exact g1_55296
theorem base_gaps : FlatGaps baseThresholds := by
  simp only [baseThresholds,FlatGaps]
  repeat' apply And.intro
  all_goals decide +kernel
theorem finite_base (n : ℕ) (hl : 256≤n) (hh : n≤55296) : G1At n := by
  apply fill_threshold_gaps 256 [288,324,384,432,486,512,576,648,729,768,864,972,1024,1152,1296,1458,1536,1728,1944,2048,2187,2304,2592,2916,3072,3456,3888,4096,4374,4608,5184,5832,6144,6561,6912,7776,8192,8748,9216,10368,11664,12288,13122,13824,15552,16384,17496,18432,19683,20736,23328,24576,26244,27648,31104,32768,34992,36864,39366,41472,46656,49152,52488,55296] base_seeds base_gaps n hl
  exact hh
#print axioms finite_base
end Erdos168G1
