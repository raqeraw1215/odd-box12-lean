import BoxTwo.Classification
import BoxTwo.Count

/-! # The odd defect-two coefficient for Box(12) -/
namespace BoxTwo
open Finset

/-- For odd order 2r+1 with r ≥ 4, exactly 30r+5 permutations have
r(r+1)-2 increasing pairs with empty open rectangle. -/
theorem odd_box12_defect_two (r : ℕ) (hr : 4 ≤ r) :
    (univ.filter (fun p : Equiv.Perm (Fin (2*r+1)) => b p = r*(r+1)-2)).card =
      30*r+5 := by
  obtain ⟨e⟩ := layer_equiv r hr
  obtain ⟨f⟩ := profile_count r hr
  have h := Fintype.card_congr (e.symm.trans f)
  rw [Fintype.card_subtype, Fintype.card_fin] at h
  exact h

end BoxTwo
