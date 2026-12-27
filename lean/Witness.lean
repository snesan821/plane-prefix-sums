import Mathlib.Data.Int.Basic

namespace Three
abbrev Point := ℤ × ℤ × ℤ

def word : List Point :=
  [(1,7,-3), (1,-7,-3), (6,4,3), (6,4,3), (1,7,-3), (1,-7,-3),
   (6,-4,3), (4,3,6), (4,3,6), (3,4,-6), (0,6,5), (5,0,6), (0,5,6),
   (6,-3,4), (4,-6,3), (5,3,5), (3,-7,-1)]

def within (p : Point) : Bool :=
  p.1.natAbs < 14 && p.2.1.natAbs < 14 && p.2.2.natAbs < 14

def avoids (p : Point) : List Point → Bool
  | [] => within p
  | v :: w => within p &&
      (avoids (p.1+v.1, p.2.1+v.2.1, p.2.2+v.2.2) w ||
       avoids (p.1-v.1, p.2.1-v.2.1, p.2.2-v.2.2) w)

theorem certificate :
    word.all (fun p => p.1^2 + p.2.1^2 + p.2.2^2 ≤ 61) = true ∧
    avoids (0,0,0) word = false := by decide

#print axioms certificate
end Three
