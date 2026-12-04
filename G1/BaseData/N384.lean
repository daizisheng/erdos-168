import G1.NumericMasks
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
def tree384_0 : PotentialTree 6 := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0) (.leaf 1)) (.branch (.leaf 1) (.leaf 2))) (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3)))) (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))))) (.branch (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4)))) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4)))) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))))) (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5)))) (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 6)))))))
def tree384_1 : PotentialTree 5 := (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 3)) (.branch (.leaf 4) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 4)))) (.branch (.branch (.branch (.leaf 4) (.leaf 4)) (.branch (.leaf 5) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 5))))) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 4))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 5)))) (.branch (.branch (.branch (.leaf 4) (.leaf 4)) (.branch (.leaf 5) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 5))))))
def tree384_2 : PotentialTree 5 := (.branch (.branch (.branch (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 5) (.leaf 6))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 7)))) (.branch (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 7))) (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 6) (.leaf 7))))) (.branch (.branch (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 5) (.leaf 6))) (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 6) (.leaf 7)))) (.branch (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 6) (.leaf 7))) (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 7) (.leaf 8))))))
def tree384_3 : PotentialTree 4 := (.branch (.branch (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 7) (.leaf 7))) (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 7) (.leaf 8)))) (.branch (.branch (.branch (.leaf 7) (.leaf 7)) (.branch (.leaf 8) (.leaf 8))) (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 8) (.leaf 9)))))
def tree384_4 : PotentialTree 3 := (.branch (.branch (.branch (.leaf 7) (.leaf 7)) (.branch (.leaf 8) (.leaf 8))) (.branch (.branch (.leaf 8) (.leaf 8)) (.branch (.leaf 9) (.leaf 9))))
def tree384_5 : PotentialTree 3 := (.branch (.branch (.branch (.leaf 8) (.leaf 9)) (.branch (.leaf 9) (.leaf 10))) (.branch (.branch (.leaf 8) (.leaf 9)) (.branch (.leaf 9) (.leaf 10))))
def tree384_6 : PotentialTree 2 := (.branch (.branch (.leaf 9) (.leaf 9)) (.branch (.leaf 10) (.leaf 10)))
def tree384_7 : PotentialTree 2 := (.branch (.branch (.leaf 9) (.leaf 10)) (.branch (.leaf 10) (.leaf 11)))
def tree384_8 : PotentialTree 1 := (.branch (.leaf 10) (.leaf 10))
def numPotential384 : ℕ → ℕ → ℕ
  | 0, s => tree384_0.evalNum s
  | 1, s => tree384_1.evalNum s
  | 2, s => tree384_2.evalNum s
  | 3, s => tree384_3.evalNum s
  | 4, s => tree384_4.evalNum s
  | 5, s => tree384_5.evalNum s
  | 6, s => tree384_6.evalNum s
  | 7, s => tree384_7.evalNum s
  | 8, s => tree384_8.evalNum s
  | _, _ => 0
def potential384 (a : ℕ) (s : ColumnMask (h384 a)) : ℕ :=
  numPotential384 a (encodeMask s)
end Erdos168G1.BaseData
