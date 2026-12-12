import BoxTwo
open Finset

#print BoxTwo.Cov
#print BoxTwo.b
#check BoxTwo.odd_box12_defect_two
#print axioms BoxTwo.odd_box12_defect_two

/-- Audit the exact statement after unfolding both local definitions. -/
theorem expanded_count (r : ℕ) (hr : 4 ≤ r) :
    (univ.filter fun p : Equiv.Perm (Fin (2*r+1)) =>
      (univ.filter fun ij : Fin (2*r+1) × Fin (2*r+1) =>
        ij.1 < ij.2 ∧ p ij.1 < p ij.2 ∧
        ∀ k, ij.1 < k → k < ij.2 → p ij.1 < p k → p k < p ij.2 → False).card
        = r*(r+1)-2).card = 30*r+5 :=
  BoxTwo.odd_box12_defect_two r hr

#check expanded_count
#print axioms expanded_count
#print axioms BoxTwo.layer_equiv
#print axioms BoxTwo.profile_count
