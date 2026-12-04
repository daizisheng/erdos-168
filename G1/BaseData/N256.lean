import G1.NumericMasks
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
def tree256_0 : PotentialTree 6 := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0) (.leaf 1)) (.branch (.leaf 1) (.leaf 2))) (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3)))) (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))))) (.branch (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4)))) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4)))) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))))) (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5)))) (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 6)))))))
def tree256_1 : PotentialTree 5 := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 4) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 4)))) (.branch (.branch (.branch (.leaf 4) (.leaf 4)) (.branch (.leaf 5) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 5))))) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 4))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 5)))) (.branch (.branch (.branch (.leaf 4) (.leaf 4)) (.branch (.leaf 5) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 5))))))
def tree256_2 : PotentialTree 4 := (.branch (.branch (.branch (.branch (.leaf 5) (.leaf 5)) (.branch (.leaf 5) (.leaf 6))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 6)))) (.branch (.branch (.branch (.leaf 5) (.leaf 5)) (.branch (.leaf 6) (.leaf 6))) (.branch (.branch (.leaf 6) (.leaf 6)) (.branch (.leaf 6) (.leaf 7)))))
def tree256_3 : PotentialTree 4 := (.branch (.branch (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 6) (.leaf 7))) (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 7) (.leaf 8)))) (.branch (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 7) (.leaf 8))) (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 8) (.leaf 9)))))
def tree256_4 : PotentialTree 3 := (.branch (.branch (.branch (.leaf 7) (.leaf 7)) (.branch (.leaf 8) (.leaf 8))) (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 8) (.leaf 9))))
def tree256_5 : PotentialTree 2 := (.branch (.branch (.leaf 8) (.leaf 8)) (.branch (.leaf 8) (.leaf 9)))
def tree256_6 : PotentialTree 2 := (.branch (.branch (.leaf 8) (.leaf 9)) (.branch (.leaf 9) (.leaf 10)))
def tree256_7 : PotentialTree 1 := (.branch (.leaf 9) (.leaf 9))
def tree256_8 : PotentialTree 1 := (.branch (.leaf 9) (.leaf 10))
def numPotential256 : ℕ → ℕ → ℕ
  | 0, s => tree256_0.evalNum s
  | 1, s => tree256_1.evalNum s
  | 2, s => tree256_2.evalNum s
  | 3, s => tree256_3.evalNum s
  | 4, s => tree256_4.evalNum s
  | 5, s => tree256_5.evalNum s
  | 6, s => tree256_6.evalNum s
  | 7, s => tree256_7.evalNum s
  | 8, s => tree256_8.evalNum s
  | _, _ => 0
def potential256 (a : ℕ) (s : ColumnMask (h256 a)) : ℕ :=
  numPotential256 a (encodeMask s)
end Erdos168G1.BaseData
