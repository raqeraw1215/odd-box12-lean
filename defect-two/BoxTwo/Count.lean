import BoxTwo.Budget
import BoxTwo.CountTable

/-!
# Counting the disjoint union of the four ordered parity-size classes

The first component m of an ordered shape is the sum of the sizes of
levels 0 and 2, so different m give disjoint tables.
-/

namespace BoxTwo
open Finset

open ProfileCount

theorem profile_count (r : ℕ) (hr : 4 ≤ r) :
    Nonempty ({P : Profile // Good r P} ≃ Fin (30*r+5)) := by
  classical
  let A := table (r-1) (r+2) 0
  let B := table (r+2) (r-1) 0
  let C := table r (r+1) 2
  let D := table (r+1) r 2
  let U := (A ∪ B) ∪ (C ∪ D)
  have a (P : Profile) := mem_table (P := P) hr (show Shape r (r-1) (r+2) 0 by simp [Shape])
  have b (P : Profile) := mem_table (P := P) hr (show Shape r (r+2) (r-1) 0 by simp [Shape])
  have c (P : Profile) := mem_table (P := P) hr (show Shape r r (r+1) 2 by simp [Shape])
  have d (P : Profile) := mem_table (P := P) hr (show Shape r (r+1) r 2 by simp [Shape])
  have members (P : Profile) : Good r P ↔ P ∈ U := by
    simp only [U, mem_union, A, B, C, D, a, b, c, d]
    constructor
    · intro g
      have h := g.shape hr
      unfold Shape at h
      tauto
    · tauto
  have ab : Disjoint A B := by
    apply disjoint_left.mpr
    intro P h g
    simp only [A, B, a, b] at h g
    omega
  have cd : Disjoint C D := by
    apply disjoint_left.mpr
    intro P h g
    simp only [C, D, c, d] at h g
    omega
  have both : Disjoint (A ∪ B) (C ∪ D) := by
    apply disjoint_left.mpr
    intro P h g
    simp only [mem_union, A, B, C, D, a, b, c, d] at h g
    omega
  have card : U.card = 30*r+5 := by
    rw [card_union_of_disjoint both, card_union_of_disjoint ab, card_union_of_disjoint cd]
    dsimp only [A, B, C, D]
    rw [table_zero (by omega) (by omega), table_zero (by omega) (by omega),
      table_two (by omega) (by omega), table_two (by omega) (by omega)]
    omega
  let e : {P : Profile // Good r P} ≃ ↥U := Equiv.subtypeEquivRight members
  exact ⟨e.trans (equivFinOfCardEq (by simpa using card))⟩

end BoxTwo
