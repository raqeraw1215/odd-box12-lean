import OddBox12.Codes

/-! # The odd penultimate coefficient of the Box(12) distribution -/

namespace OddBox12

open Classification Finset

/-- For n = 2r+1, r ≥ 3, precisely 8r+2 permutations have r(r+1)-1
increasing pairs with an empty open rectangle. Both coordinates use Fin n. -/
theorem odd_box12_penultimate (r : ℕ) (hr : 3 ≤ r) :
    (univ.filter (fun p : Equiv.Perm (Fin (2*r+1)) => b p = r*(r+1)-1)).card = 8*r+2 := by
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice (exists_perm hr)
  symm
  calc
    8*r+2 = (univ : Finset (Code r)).card := by
      simp [Code, Key]
      omega
    _ = _ := by
      apply card_bij (fun c _ => g c)
      · intro c _
        exact mem_filter.mpr ⟨mem_univ _, in_layer hr (hg c)⟩
      · intro c _ d _ e
        exact same_code hr (hg c) (e.symm ▸ hg d)
      · intro p hp
        obtain ⟨c,hc⟩ := exists_code hr (mem_filter.mp hp).2
        exact ⟨c, mem_univ c, same_perm (hg c) hc⟩

end OddBox12
