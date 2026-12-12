import BoxTwo.Scan
import BoxTwo.Budget
import BoxTwo.Realize
import BoxTwo.Graph

/-!
# The bijection between target permutations and profiles

All witnesses (a dominating edge, order isomorphisms and labels) disappear
from the result. The two uniqueness directions are proved separately.
-/

namespace BoxTwo
open Finset Labels

variable {r : ℕ} {P Q : Profile} {p : Equiv.Perm (Fin (2*r+1))}

/-- Construct the two orders independently and read the second in the first. -/
theorem perm_exists (hr : 4 ≤ r) (g : Good r P) :
    ∃ q : Equiv.Perm (Fin (2*r+1)), Rep P q := by
  obtain ⟨e,hx⟩ := realize g (g.bounds hr) false
  obtain ⟨f,hy⟩ := realize g (g.bounds hr) true
  refine ⟨e.symm.trans f,e,hx,?_⟩
  have eq : e.trans (e.symm.trans f) = f := by
    apply Equiv.ext
    intro x
    simp
  rwa [eq]

theorem in_layer (hr : 4 ≤ r) (g : Good r P) (rep : Rep P p) :
    b p = r*(r+1)-2 := by
  obtain ⟨e,hx,hy⟩ := rep
  have H := rep_height g (g.bounds hr) hx hy
  exact Nat.add_right_cancel ((rep_score g.stop g.fits hx hy H).symm.trans g.score)

/-- Any target permutation supplies its own normalized levels and gap set. -/
theorem profile_exists (hr : 4 ≤ r) (hp : b p = r*(r+1)-2) :
    ∃ P, Good r P ∧ Rep P p := by
  have dom := anchor_of_count hr hp
  obtain ⟨h,H⟩ := height_exists dom
  obtain ⟨e,he,ho⟩ := label h
  let P : Profile := ⟨widths h, scan e p⟩
  have hx : OrderSpec P false e := orders_of_height H he ho false
  have hy : OrderSpec P true (e.trans p) := orders_of_height H he ho true
  have stop : ∀ i, 4 ≤ i → P.s i = 0 := ends H
  have fits : ∀ i c a b, (i,c,a,b) ∈ P.gaps → a < P.s i ∧ b < P.s (i+1) :=
    fun _ _ _ _ hg => scan_fits hg
  have hrep : (fun i => (e.symm i).l) = h := by
    funext i
    simpa using (he (e.symm i)).symm
  refine ⟨P,⟨?_,⟨positive.mpr H.zero,positive.mpr (H.one dom)⟩,?_,stop,fits,?_,?_⟩,e,hx,hy⟩
  · obtain ⟨f⟩ := ptEquiv stop rfl
    have eq := Fintype.card_congr (f.symm.trans e)
    simpa using eq
  · intro h3
    obtain ⟨i,hi⟩ := positive.mp (show 0 < widths h 3 from h3)
    exact positive.mpr (H.full dom (i := i) (by omega))
  · intro i c a b hg
    cases c
    · exact down_of_orders fits hx hg
    · exact down_of_orders fits hy hg
  · have H' : Height p (fun i => (e.symm i).l) := hrep.symm ▸ H
    rw [rep_score stop fits hx hy H',hp]

/-- First identify the level function, then the widths, labels and gaps. -/
theorem profile_unique (hr : 4 ≤ r) (g : Good r P) (g' : Good r Q)
    (a : Rep P p) (b' : Rep Q p) : P = Q := by
  have dom := anchor_of_count hr (in_layer hr g a)
  obtain ⟨s,t⟩ := P
  obtain ⟨s',t'⟩ := Q
  obtain ⟨e,hx,hy⟩ := a
  obtain ⟨f,kx,ky⟩ := b'
  have hh := height_unique dom (rep_height g (g.bounds hr) hx hy)
    (rep_height g' (g'.bounds hr) kx ky)
  have hs : s = s' := by
    funext l
    exact (level_card e l).symm.trans
      ((congrArg (fun h => widths h l) hh).trans (level_card f l))
  subst s'
  have hE : e = f := label_unique hx.same kx.same hh
  subst f
  exact Profile.ext rfl ((scan_recovers g.fits hx hy).symm.trans (scan_recovers g'.fits kx ky))

/-- Classification before evaluating its size. -/
theorem layer_equiv (r : ℕ) (hr : 4 ≤ r) :
    Nonempty ({P : Profile // Good r P} ≃
      {p : Equiv.Perm (Fin (2*r+1)) // b p = r*(r+1)-2}) := by
  let C := {P : Profile // Good r P}
  let T := {p : Equiv.Perm (Fin (2*r+1)) // b p = r*(r+1)-2}
  have h (x : C) : ∃ q : T, Rep x.val q.val := by
    obtain ⟨q,hq⟩ := perm_exists hr x.property
    exact ⟨⟨q,in_layer hr x.property hq⟩, hq⟩
  choose F hF using h
  refine ⟨Equiv.ofBijective F ⟨?_,?_⟩⟩
  · intro x y he
    apply Subtype.ext
    apply profile_unique hr x.property y.property (hF x)
    rw [he]
    exact hF y
  · intro q
    obtain ⟨P,g,hq⟩ := profile_exists hr q.property
    exact ⟨⟨P,g⟩, Subtype.ext (rep_unique (hF ⟨P,g⟩) hq)⟩

end BoxTwo
