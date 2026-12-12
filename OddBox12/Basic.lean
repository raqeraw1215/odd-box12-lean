import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

namespace OddBox12
variable {n : ℕ}

def Cov (p : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  i < j ∧ p i < p j ∧ ∀ k, i < k → k < j → p i < p k → p k < p j → False

structure Frame (p : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) (x y : Fin n) : Prop where
  part : ∀ i, i ∈ B ↔ i ∉ A
  left : x ∈ A
  right : y ∈ B
  edges : ∀ i j, (Cov p i j ∨ Cov p j i) ↔
    ((i ∈ A ∧ j ∈ B ∧ (i ≠ x ∨ j ≠ y)) ∨ (j ∈ A ∧ i ∈ B ∧ (j ≠ x ∨ i ≠ y)))

end OddBox12
