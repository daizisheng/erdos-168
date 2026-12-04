import G1.NumericMasks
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
def tree1296_0 : PotentialTree 7 := (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 0) (.leaf 1)) (.branch (.leaf 1) (.leaf 2))) (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3)))) (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))))) (.branch (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4)))) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4)))) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))))) (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5)))) (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 6))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 1) (.leaf 2)) (.branch (.leaf 2) (.leaf 3))) (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4)))) (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))))) (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5)))) (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 6)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 2) (.leaf 3)) (.branch (.leaf 3) (.leaf 4))) (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5)))) (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 6))))) (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 6)))) (.branch (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 6))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 7))))))))
def tree1296_1 : PotentialTree 6 := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 3) (.leaf 4)) (.branch (.leaf 4) (.leaf 4))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 5)))) (.branch (.branch (.branch (.leaf 4) (.leaf 4)) (.branch (.leaf 5) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 5))))) (.branch (.branch (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 5))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 6)))) (.branch (.branch (.branch (.leaf 5) (.leaf 5)) (.branch (.leaf 6) (.leaf 6))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 6)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 4) (.leaf 4)) (.branch (.leaf 5) (.leaf 5))) (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 5)))) (.branch (.branch (.branch (.leaf 5) (.leaf 5)) (.branch (.leaf 6) (.leaf 6))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 6))))) (.branch (.branch (.branch (.branch (.leaf 4) (.leaf 5)) (.branch (.leaf 5) (.leaf 5))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 6)))) (.branch (.branch (.branch (.leaf 5) (.leaf 5)) (.branch (.leaf 6) (.leaf 6))) (.branch (.branch (.leaf 5) (.leaf 6)) (.branch (.leaf 6) (.leaf 6)))))))
def tree1296_2 : PotentialTree 6 := (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 6) (.leaf 7))) (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 7) (.leaf 8)))) (.branch (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 7) (.leaf 8))) (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 7) (.leaf 8))))) (.branch (.branch (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 6) (.leaf 7))) (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 7) (.leaf 8)))) (.branch (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 7) (.leaf 8))) (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 8) (.leaf 9)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 6) (.leaf 7))) (.branch (.branch (.leaf 6) (.leaf 7)) (.branch (.leaf 7) (.leaf 8)))) (.branch (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 7) (.leaf 8))) (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 8) (.leaf 9))))) (.branch (.branch (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 7) (.leaf 8))) (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 8) (.leaf 9)))) (.branch (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 8) (.leaf 9))) (.branch (.branch (.leaf 8) (.leaf 9)) (.branch (.leaf 8) (.leaf 9)))))))
def tree1296_3 : PotentialTree 5 := (.branch (.branch (.branch (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 8) (.leaf 9))) (.branch (.branch (.leaf 7) (.leaf 8)) (.branch (.leaf 8) (.leaf 9)))) (.branch (.branch (.branch (.leaf 8) (.leaf 8)) (.branch (.leaf 9) (.leaf 9))) (.branch (.branch (.leaf 8) (.leaf 9)) (.branch (.leaf 9) (.leaf 10))))) (.branch (.branch (.branch (.branch (.leaf 8) (.leaf 9)) (.branch (.leaf 9) (.leaf 9))) (.branch (.branch (.leaf 8) (.leaf 9)) (.branch (.leaf 9) (.leaf 10)))) (.branch (.branch (.branch (.leaf 9) (.leaf 9)) (.branch (.leaf 10) (.leaf 10))) (.branch (.branch (.leaf 9) (.leaf 10)) (.branch (.leaf 10) (.leaf 11))))))
def tree1296_4 : PotentialTree 5 := (.branch (.branch (.branch (.branch (.branch (.leaf 9) (.leaf 10)) (.branch (.leaf 9) (.leaf 10))) (.branch (.branch (.leaf 9) (.leaf 10)) (.branch (.leaf 10) (.leaf 11)))) (.branch (.branch (.branch (.leaf 10) (.leaf 11)) (.branch (.leaf 10) (.leaf 11))) (.branch (.branch (.leaf 10) (.leaf 11)) (.branch (.leaf 11) (.leaf 12))))) (.branch (.branch (.branch (.branch (.leaf 9) (.leaf 10)) (.branch (.leaf 9) (.leaf 10))) (.branch (.branch (.leaf 10) (.leaf 11)) (.branch (.leaf 10) (.leaf 11)))) (.branch (.branch (.branch (.leaf 10) (.leaf 11)) (.branch (.leaf 10) (.leaf 11))) (.branch (.branch (.leaf 11) (.leaf 12)) (.branch (.leaf 11) (.leaf 12))))))
def tree1296_5 : PotentialTree 4 := (.branch (.branch (.branch (.branch (.leaf 10) (.leaf 11)) (.branch (.leaf 11) (.leaf 12))) (.branch (.branch (.leaf 10) (.leaf 11)) (.branch (.leaf 11) (.leaf 12)))) (.branch (.branch (.branch (.leaf 11) (.leaf 11)) (.branch (.leaf 12) (.leaf 12))) (.branch (.branch (.leaf 11) (.leaf 12)) (.branch (.leaf 12) (.leaf 13)))))
def tree1296_6 : PotentialTree 3 := (.branch (.branch (.branch (.leaf 11) (.leaf 11)) (.branch (.leaf 12) (.leaf 12))) (.branch (.branch (.leaf 12) (.leaf 12)) (.branch (.leaf 13) (.leaf 13))))
def tree1296_7 : PotentialTree 3 := (.branch (.branch (.branch (.leaf 12) (.leaf 13)) (.branch (.leaf 13) (.leaf 14))) (.branch (.branch (.leaf 12) (.leaf 13)) (.branch (.leaf 13) (.leaf 14))))
def tree1296_8 : PotentialTree 2 := (.branch (.branch (.leaf 13) (.leaf 13)) (.branch (.leaf 14) (.leaf 14)))
def tree1296_9 : PotentialTree 1 := (.branch (.leaf 13) (.leaf 14))
def tree1296_10 : PotentialTree 1 := (.branch (.leaf 13) (.leaf 14))
def numPotential1296 : ℕ → ℕ → ℕ
  | 0, s => tree1296_0.evalNum s
  | 1, s => tree1296_1.evalNum s
  | 2, s => tree1296_2.evalNum s
  | 3, s => tree1296_3.evalNum s
  | 4, s => tree1296_4.evalNum s
  | 5, s => tree1296_5.evalNum s
  | 6, s => tree1296_6.evalNum s
  | 7, s => tree1296_7.evalNum s
  | 8, s => tree1296_8.evalNum s
  | 9, s => tree1296_9.evalNum s
  | 10, s => tree1296_10.evalNum s
  | _, _ => 0
def potential1296 (a : ℕ) (s : ColumnMask (h1296 a)) : ℕ :=
  numPotential1296 a (encodeMask s)
end Erdos168G1.BaseData
