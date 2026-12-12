import OddBox12

open Finset

#print OddBox12.Cov
#print OddBox12.b
#check OddBox12.odd_box12_penultimate
#print axioms OddBox12.odd_box12_penultimate

/-- A second statement, without the project definitions of Cov or b. -/
theorem expanded_count (r : ℕ) (hr : 3 ≤ r) :
    (univ.filter fun p : Equiv.Perm (Fin (2*r+1)) =>
      (univ.filter fun ij : Fin (2*r+1) × Fin (2*r+1) =>
        ij.1 < ij.2 ∧ p ij.1 < p ij.2 ∧
        ∀ k, ij.1 < k → k < ij.2 → p ij.1 < p k → p k < p ij.2 → False).card
        = r*(r+1)-1).card = 8*r+2 :=
  OddBox12.odd_box12_penultimate r hr

#check expanded_count
#print axioms expanded_count
#print axioms OddBox12.near_graph
#print axioms OddBox12.on_layer
#print axioms OddBox12.chain_unique
#print axioms OddBox12.gap_unique
#print axioms OddBox12.makeChain
#print axioms OddBox12.makeGap
#print axioms OddBox12.Classification.exists_code
#print axioms OddBox12.Classification.exists_perm
#print axioms OddBox12.Classification.same_code
#print axioms OddBox12.Classification.same_perm
