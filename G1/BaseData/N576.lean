import G1.NumericMasks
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
def tree576_0 : PotentialTree 6 := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0) (.leaf 1)) (.branch (.leaf 1) (.leaf 2))) (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3)))) (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))))) (.branch (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4)))) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4)))) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))))) (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5)))) (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 6)))))))
def tree576_1 : PotentialTree 6 := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 4) (.leaf 5)))) (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 4) (.leaf 5))))) (.branch (.branch (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 4) (.leaf 5))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 5) (.leaf 6)))) (.branch (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 6))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 5) (.leaf 6)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 4) (.leaf 5)))) (.branch (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 6))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 5) (.leaf 6))))) (.branch (.branch (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 4) (.leaf 5))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 5) (.leaf 6)))) (.branch (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 6))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 5) (.leaf 6)))))))
def tree576_2 : PotentialTree 5 := (.branch (.branch (.branch (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 6))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 7)))) (.branch (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 7))) (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 7) (.leaf 7))))) (.branch (.branch (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 6))) (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 7) (.leaf 7)))) (.branch (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 7) (.leaf 7))) (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 7) (.leaf 8))))))
def tree576_3 : PotentialTree 4 := (.branch (.branch (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 7) (.leaf 7))) (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 8) (.leaf 8)))) (.branch (.branch (.branch (.leaf 7) (.leaf 7)) (.branch (.leaf 8) (.leaf 8))) (.branch (.branch (.leaf 8) (.leaf 8)) (.branch (.leaf 9) (.leaf 9)))))
def tree576_4 : PotentialTree 4 := (.branch (.branch (.branch (.branch (.leaf 8) (.leaf 9)) (.branch (.leaf 8) (.leaf 9))) (.branch (.branch (.leaf 8) (.leaf 9)) (.branch (.leaf 9) (.leaf 10)))) (.branch (.branch (.branch (.leaf 8) (.leaf 9)) (.branch (.leaf 9) (.leaf 10))) (.branch (.branch (.leaf 9) (.leaf 10)) (.branch (.leaf 9) (.leaf 10)))))
def tree576_5 : PotentialTree 3 := (.branch (.branch (.branch (.leaf 9) (.leaf 9)) (.branch (.leaf 10) (.leaf 10))) (.branch (.branch (.leaf 9) (.leaf 10)) (.branch (.leaf 10) (.leaf 11))))
def tree576_6 : PotentialTree 3 := (.branch (.branch (.branch (.leaf 10) (.leaf 11)) (.branch (.leaf 10) (.leaf 11))) (.branch (.branch (.leaf 10) (.leaf 11)) (.branch (.leaf 11) (.leaf 12))))
def tree576_7 : PotentialTree 2 := (.branch (.branch (.leaf 10) (.leaf 11)) (.branch (.leaf 11) (.leaf 12)))
def tree576_8 : PotentialTree 1 := (.branch (.leaf 11) (.leaf 11))
def tree576_9 : PotentialTree 1 := (.branch (.leaf 11) (.leaf 12))
def numPotential576 : ℕ → ℕ → ℕ
  | 0, s => tree576_0.evalNum s
  | 1, s => tree576_1.evalNum s
  | 2, s => tree576_2.evalNum s
  | 3, s => tree576_3.evalNum s
  | 4, s => tree576_4.evalNum s
  | 5, s => tree576_5.evalNum s
  | 6, s => tree576_6.evalNum s
  | 7, s => tree576_7.evalNum s
  | 8, s => tree576_8.evalNum s
  | 9, s => tree576_9.evalNum s
  | _, _ => 0
def potential576 (a : ℕ) (s : ColumnMask (h576 a)) : ℕ :=
  numPotential576 a (encodeMask s)
end Erdos168G1.BaseData
