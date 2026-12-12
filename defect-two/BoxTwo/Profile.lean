import BoxTwo.Basic
import Mathlib.SetTheory.Cardinal.Finite
namespace BoxTwo
open Finset

/-- Lower level, choice of coordinate (false for position), then distances
from the two adjacent ends in that coordinate, starting at zero. -/
abbrev Cell := ℕ × Bool × ℕ × ℕ

@[ext] structure Profile where
  s : ℕ → ℕ
  gaps : Finset Cell

def mass (s : ℕ → ℕ) := s 0 + s 1 + s 2 + s 3
def cap (s : ℕ → ℕ) := s 0 * s 1 + s 1 * s 2 + s 2 * s 3

structure Good (r : ℕ) (P : Profile) : Prop where
  size : mass P.s = 2*r+1
  pos : 0 < P.s 0 ∧ 0 < P.s 1
  tail : P.s 3 > 0 → P.s 2 > 0
  stop : ∀ i, 4 ≤ i → P.s i = 0
  fits : ∀ i c a b, (i,c,a,b) ∈ P.gaps → a < P.s i ∧ b < P.s (i+1)
  down : ∀ i c a b, (i,c,a,b) ∈ P.gaps → ∀ x y, x ≤ a → y ≤ b → (i,c,x,y) ∈ P.gaps
  score : cap P.s = r*(r+1)-2 + P.gaps.card

end BoxTwo
