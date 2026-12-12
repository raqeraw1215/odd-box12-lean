import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases

namespace BoxTwo
open Finset
variable {n : ℕ}

/-- The two strict open intervals form an empty rectangle.
The convention and definition follow the companion OddBox12 project. -/
def Cov (p : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  i < j ∧ p i < p j ∧ ∀ k, i < k → k < j → p i < p k → p k < p j → False

instance covDecidable (p : Equiv.Perm (Fin n)) : DecidableRel (Cov p) :=
  fun i j => by unfold Cov; infer_instance

def b (p : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter (fun z : Fin n × Fin n => Cov p z.1 z.2)).card

def Anchor (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ u v, Cov p u v ∧ ∀ i, Cov p i u ∨ Cov p i v ∨ Cov p u i ∨ Cov p v i

structure Height (p : Equiv.Perm (Fin n)) (h : Fin n → ℕ) : Prop where
  zero : ∃ i, h i = 0
  bound : ∀ i, h i ≤ 3
  rise : ∀ i j, i < j → p i < p j → h i < h j
  far : ∀ i j, h i + 2 ≤ h j → i < j ∧ p i < p j
  step : ∀ i j, Cov p i j → h i+1 = h j

end BoxTwo
