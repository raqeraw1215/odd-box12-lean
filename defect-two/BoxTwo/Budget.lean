import BoxTwo.Board

namespace BoxTwo

/-- Ordered parity class sizes and total missing pairs across the classes. -/
def Shape (r m n d : ℕ) : Prop :=
    (m = r-1 ∧ n = r+2 ∧ d = 0) ∨ (m = r+2 ∧ n = r-1 ∧ d = 0) ∨
    (m = r ∧ n = r+1 ∧ d = 2) ∨ (m = r+1 ∧ n = r ∧ d = 2)

private theorem shape_iff {r m n d : ℕ} (hr : 4 ≤ r) :
    Shape r m n d ↔ m+n = 2*r+1 ∧ m*n = r*(r+1)-2 + d := by
  have ht : 2 ≤ r*(r+1) := by nlinarith
  have hp : (r-1)*(r+2) = r*(r+1)-2 := by
    rw [Nat.sub_mul, one_mul]
    rw [Nat.mul_add, Nat.mul_add]
    simp only [Nat.mul_one, Nat.mul_two]
    omega
  constructor
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by rw [Nat.mul_comm, hp]; omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by rw [Nat.mul_comm]; omega⟩
  · rintro ⟨hs, he⟩
    have bd (a b : ℕ) (h1 : a+b = 2*r+1) (h2 : r*(r+1) ≤ a*b+2) : r-1 ≤ a := by
      by_contra! ha
      have h3 : a+2 ≤ r := by omega
      zify at h1 h2 h3
      nlinarith [sq_nonneg ((a : ℤ) - r + 2)]
    have hm := bd m n hs (by omega)
    have hn := bd n m (by omega) (by rw [Nat.mul_comm n m]; omega)
    have cases : (m = r-1 ∧ n = r+2) ∨ (m = r+2 ∧ n = r-1) ∨
        (m = r ∧ n = r+1) ∨ (m = r+1 ∧ n = r) := by omega
    unfold Shape
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · omega
    · rw [Nat.mul_comm] at he
      omega
    · omega
    · rw [Nat.mul_comm] at he
      omega

variable {P : Profile} {r : ℕ}

private theorem expand_cap (s : ℕ → ℕ) :
    (s 0+s 2)*(s 1+s 3) = cap s + s 0*s 3 := by unfold cap; ring

theorem Good.shape (g : Good r P) (hr : 4 ≤ r) :
    Shape r (P.s 0+P.s 2) (P.s 1+P.s 3) (P.s 0*P.s 3+P.gaps.card) := by
  rw [shape_iff hr, expand_cap, g.score]
  have := g.size
  unfold mass at this
  omega

theorem of_shape (hr : 4 ≤ r)
    (h : Shape r (P.s 0+P.s 2) (P.s 1+P.s 3) (P.s 0*P.s 3+P.gaps.card)) :
    mass P.s = 2*r+1 ∧ cap P.s = r*(r+1)-2 + P.gaps.card := by
  rw [shape_iff hr, expand_cap] at h
  unfold mass
  omega

theorem Good.bounds (g : Good r P) (hr : 4 ≤ r) : Bounds P := by
  have h := g.shape hr
  unfold Shape at h
  obtain ⟨ha,hb⟩ := g.pos
  have hn := g.tail
  have ha' : P.s 3 ≤ P.s 0 * P.s 3 := by nlinarith
  constructor
  · omega
  · intro hd
    have hd' : P.s 0 ≤ P.s 0 * P.s 3 := by nlinarith
    omega

end BoxTwo
