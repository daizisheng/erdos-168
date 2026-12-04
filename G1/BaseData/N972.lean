import G1.NumericMasks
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
def tree972_0 : PotentialTree 7 := (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0) (.leaf 1)) (.branch (.leaf 1) (.leaf 2))) (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3)))) (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))))) (.branch (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4)))) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4)))) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))))) (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5)))) (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 6))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4)))) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))))) (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5)))) (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 6)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5)))) (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 6))))) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 6)))) (.branch (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 6))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 7))))))))
def tree972_1 : PotentialTree 6 := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 4))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 5)))) (.branch (.branch (.branch (.leaf 4) (.leaf 4)) (.branch (.leaf 5) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 5))))) (.branch (.branch (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 5))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 6)))) (.branch (.branch (.branch (.leaf 5) (.leaf 5)) (.branch (.leaf 6) (.leaf 6))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 6)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 4) (.leaf 4)) (.branch (.leaf 5) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 5)))) (.branch (.branch (.branch (.leaf 5) (.leaf 5)) (.branch (.leaf 6) (.leaf 6))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 6))))) (.branch (.branch (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 5))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 6)))) (.branch (.branch (.branch (.leaf 5) (.leaf 5)) (.branch (.leaf 6) (.leaf 6))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 6)))))))
def tree972_2 : PotentialTree 6 := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 6) (.leaf 7))) (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 7) (.leaf 8)))) (.branch (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 7) (.leaf 8))) (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 7) (.leaf 8))))) (.branch (.branch (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 6) (.leaf 7))) (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 7) (.leaf 8)))) (.branch (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 7) (.leaf 8))) (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 8) (.leaf 9)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 6) (.leaf 7))) (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 7) (.leaf 8)))) (.branch (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 7) (.leaf 8))) (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 8) (.leaf 9))))) (.branch (.branch (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 7) (.leaf 8))) (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 8) (.leaf 9)))) (.branch (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 8) (.leaf 9))) (.branch (.branch (.leaf 8) (.leaf 9)) (.branch (.leaf 8) (.leaf 9)))))))
def tree972_3 : PotentialTree 5 := (.branch (.branch (.branch (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 8) (.leaf 9))) (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 8) (.leaf 9)))) (.branch (.branch (.branch (.leaf 8) (.leaf 8)) (.branch (.leaf 9) (.leaf 9))) (.branch (.branch (.leaf 8) (.leaf 9)) (.branch (.leaf 9) (.leaf 10))))) (.branch (.branch (.branch (.branch (.leaf 8) (.leaf 9)) (.branch (.leaf 9) (.leaf 9))) (.branch (.branch (.leaf 8) (.leaf 9)) (.branch (.leaf 9) (.leaf 10)))) (.branch (.branch (.branch (.leaf 9) (.leaf 9)) (.branch (.leaf 10) (.leaf 10))) (.branch (.branch (.leaf 9) (.leaf 10)) (.branch (.leaf 10) (.leaf 11))))))
def tree972_4 : PotentialTree 4 := (.branch (.branch (.branch (.branch (.leaf 9) (.leaf 9)) (.branch (.leaf 9) (.leaf 10))) (.branch (.branch (.leaf 10) (.leaf 10)) (.branch (.leaf 10) (.leaf 11)))) (.branch (.branch (.branch (.leaf 9) (.leaf 9)) (.branch (.leaf 10) (.leaf 10))) (.branch (.branch (.leaf 10) (.leaf 10)) (.branch (.leaf 11) (.leaf 11)))))
def tree972_5 : PotentialTree 4 := (.branch (.branch (.branch (.branch (.leaf 10) (.leaf 11)) (.branch (.leaf 11) (.leaf 12))) (.branch (.branch (.leaf 10) (.leaf 11)) (.branch (.leaf 11) (.leaf 12)))) (.branch (.branch (.branch (.leaf 10) (.leaf 11)) (.branch (.leaf 11) (.leaf 12))) (.branch (.branch (.leaf 11) (.leaf 12)) (.branch (.leaf 12) (.leaf 13)))))
def tree972_6 : PotentialTree 3 := (.branch (.branch (.branch (.leaf 11) (.leaf 11)) (.branch (.leaf 12) (.leaf 12))) (.branch (.branch (.leaf 12) (.leaf 12)) (.branch (.leaf 13) (.leaf 13))))
def tree972_7 : PotentialTree 2 := (.branch (.branch (.leaf 12) (.leaf 13)) (.branch (.leaf 12) (.leaf 13)))
def tree972_8 : PotentialTree 2 := (.branch (.branch (.leaf 12) (.leaf 13)) (.branch (.leaf 13) (.leaf 14)))
def tree972_9 : PotentialTree 1 := (.branch (.leaf 13) (.leaf 13))
def numPotential972 : ℕ → ℕ → ℕ
  | 0, s => tree972_0.evalNum s
  | 1, s => tree972_1.evalNum s
  | 2, s => tree972_2.evalNum s
  | 3, s => tree972_3.evalNum s
  | 4, s => tree972_4.evalNum s
  | 5, s => tree972_5.evalNum s
  | 6, s => tree972_6.evalNum s
  | 7, s => tree972_7.evalNum s
  | 8, s => tree972_8.evalNum s
  | 9, s => tree972_9.evalNum s
  | _, _ => 0
def potential972 (a : ℕ) (s : ColumnMask (h972 a)) : ℕ :=
  numPotential972 a (encodeMask s)
end Erdos168G1.BaseData
