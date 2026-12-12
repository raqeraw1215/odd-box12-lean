import BoxTwo.Score
import BoxTwo.Naming

/-! Reading the two coordinates of a permutation into Ferrers diagrams. -/
namespace BoxTwo.Labels
open Finset
variable {n : ℕ} {s : ℕ → ℕ} {P : Profile} {c : Bool} {i a b : ℕ}

def axis (e : Pt s ≃ Fin n) (p : Equiv.Perm (Fin n)) (c : Bool) : Pt s ≃ Fin n :=
  if c then e.trans p else e

def scan (e : Pt s ≃ Fin n) (p : Equiv.Perm (Fin n)) : Finset Cell :=
  letI := Fintype.ofEquiv _ e.symm
  (univ.filter fun t : Bool × Pt s × Pt s =>
    t.2.1.l + 1 = t.2.2.l ∧ axis e p t.1 t.2.2 < axis e p t.1 t.2.1).image
    fun t => cell t.1 t.2.1 t.2.2

variable {e : Pt s ≃ Fin n} {p : Equiv.Perm (Fin n)}

theorem mem_scan {g : Cell} : g ∈ scan e p ↔
    ∃ c x y, x.l + 1 = y.l ∧ axis e p c y < axis e p c x ∧ cell c x y = g := by
  unfold scan
  simp only [mem_image,mem_filter,mem_univ,true_and,Prod.exists,and_assoc]

theorem scan_gap {x y : Pt s} (h : x.l+1 = y.l) :
    axis e p c y < axis e p c x ↔ cell c x y ∈ scan e p := by
  refine ⟨fun h' => mem_scan.mpr ⟨c,x,y,h,h',rfl⟩,?_⟩
  intro hg
  obtain ⟨d,u,v,hu,hv,he⟩ := mem_scan.mp hg
  obtain ⟨rfl,rfl⟩ := cell_injective hu h he
  have hdc : d = c := congrArg (fun g : Cell => g.2.1) he
  rwa [← hdc]

theorem scan_fits (h : (i,c,a,b) ∈ scan e p) : a < s i ∧ b < s (i+1) := by
  obtain ⟨d,x,y,hx,_,he⟩ := mem_scan.mp h
  simp only [cell,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl,rfl⟩ := he
  rw [hx]
  exact ⟨by have := x.lt; omega,idx_lt _ _⟩

theorem down_of_orders (fits : ∀ i c a b, (i,c,a,b) ∈ P.gaps → a < P.s i ∧ b < P.s (i+1))
    {f : Pt P.s ≃ Fin n} (F : OrderSpec P c f) (h : (i,c,a,b) ∈ P.gaps)
    (u v : ℕ) (hu : u ≤ a) (hv : v ≤ b) : (i,c,u,v) ∈ P.gaps := by
  obtain ⟨ha,hb⟩ := fits _ _ _ _ h
  obtain ⟨x,y,hxy,he⟩ := realize_cell c ha hb
  obtain ⟨z,w,hzw,hf⟩ := realize_cell c (hu.trans_lt ha) (hv.trans_lt hb)
  rw [← he, ← F.gap _ _ hxy] at h
  rw [← hf, ← F.gap _ _ hzw]
  simp only [cell,Prod.mk.injEq] at he hf
  have xz : x.l = z.l := he.1.trans hf.1.symm
  have yw : y.l = w.l := by omega
  have hx := idx_lt c x
  have hz := idx_lt c z
  rw [xz] at hx he
  have h1 : f w ≤ f y := le_of_not_gt (fun g => by
    have := (F.same _ _ yw).mp g
    omega)
  have h2 : f x ≤ f z := le_of_not_gt (fun g => by
    have := (F.same _ _ xz.symm).mp g
    omega)
  exact h1.trans_lt (h.trans_le h2)

theorem orders_of_height {h : Fin n → ℕ} (H : Height p h) (he : ∀ x, h (e x) = x.l)
    (ho : ∀ x y, x.l = y.l → (e x < e y ↔ x.k < y.k)) (d : Bool) :
    OrderSpec ⟨s,scan e p⟩ d (axis e p d) := by
  refine ⟨?_,?_,fun _ _ a => scan_gap a⟩
  · intro x y hxy
    change x.l = y.l at hxy
    cases d
    · exact ho _ _ hxy
    · change p (e x) < p (e y) ↔ s x.l - 1 - x.k < s y.l - 1 - y.k
      have ht : p (e x) < p (e y) ↔ e y < e x := by
        constructor
        · intro hh
          rcases lt_trichotomy (e y) (e x) with lt|eq|gt
          · exact lt
          · rw [eq] at hh
            exact (lt_irrefl _ hh).elim
          · have := H.rise _ _ gt hh
            rw [he, he, hxy] at this
            exact (lt_irrefl _ this).elim
        · intro hh
          have ne := p.injective.ne hh.ne
          by_contra hle
          have := H.rise _ _ hh (lt_of_le_of_ne (le_of_not_gt hle) ne)
          rw [he, he, hxy] at this
          exact (lt_irrefl _ this).elim
      rw [ht,ho y x hxy.symm,hxy]
      have hx : x.k < s x.l := x.lt
      have hy : y.k < s y.l := y.lt
      rw [hxy] at hx
      omega
  · intro x y hd
    have hfar := H.far (e x) (e y) (by rw [he,he]; exact hd)
    cases d
    · exact hfar.1
    · exact hfar.2

theorem scan_recovers {f : Pt P.s ≃ Fin n}
    (fits : ∀ i c a b, (i,c,a,b) ∈ P.gaps → a < P.s i ∧ b < P.s (i+1))
    (hx : OrderSpec P false f) (hy : OrderSpec P true (f.trans p)) :
    scan f p = P.gaps := by
  have spec (d : Bool) : OrderSpec P d (axis f p d) := by
    cases d
    · exact hx
    · exact hy
  ext ⟨j,d,u,v⟩
  constructor
  · intro hg
    obtain ⟨k,x,y,hs,lt,he⟩ := mem_scan.mp hg
    rw [← he]
    exact ((spec k).gap x y hs).mp lt
  · intro hg
    obtain ⟨ha,hb⟩ := fits _ _ _ _ hg
    obtain ⟨x,y,hs,he⟩ := realize_cell d ha hb
    rw [← he, ← scan_gap hs, (spec d).gap x y hs, he]
    exact hg

end BoxTwo.Labels
