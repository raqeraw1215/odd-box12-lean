import BoxTwo.Board
import BoxTwo.Height
import Mathlib.Data.Finset.Sort

/-! Recovering the labels of a point from a permutation and its heights. -/
namespace BoxTwo
open Finset
variable {n : ℕ} {s : ℕ → ℕ} {p q : Equiv.Perm (Fin n)} {P : Profile}

namespace Labels

def row (h : Fin n → ℕ) (l : ℕ) := univ.filter fun i => h i = l
def widths (h : Fin n → ℕ) (l : ℕ) := (row h l).card

theorem mem_row {h : Fin n → ℕ} {l : ℕ} {i : Fin n} : i ∈ row h l ↔ h i = l := by
  simp [row]

theorem positive {h : Fin n → ℕ} {l : ℕ} : 0 < widths h l ↔ ∃ i, h i = l := by
  simp [widths,card_pos,Finset.Nonempty,mem_row]

theorem ends {h : Fin n → ℕ} (H : Height p h) : ∀ l, 4 ≤ l → widths h l = 0 := by
  intro l hl
  by_contra! hs
  obtain ⟨i,hi⟩ := positive.mp (Nat.pos_of_ne_zero hs)
  have := H.bound i
  omega

/-- Each level is labelled by its position order. -/
theorem label (h : Fin n → ℕ) :
    ∃ e : Pt (widths h) ≃ Fin n, (∀ x, h (e x) = x.l) ∧
      ∀ x y, x.l = y.l → (e x < e y ↔ x.k < y.k) := by
  let f (x : Pt (widths h)) := (row h x.l).orderEmbOfFin rfl ⟨x.k,x.lt⟩
  have lev (x : Pt (widths h)) : h (f x) = x.l := mem_row.mp (orderEmbOfFin_mem _ _ _)
  have inc : ∀ x y, x.l = y.l → (f x < f y ↔ x.k < y.k) := by
    rintro ⟨l,k,hk⟩ ⟨m,j,hj⟩ hl
    change l = m at hl
    subst m
    exact (row h l |>.orderEmbOfFin rfl).lt_iff_lt
  have inj : Function.Injective f := by
    intro x y he
    have eq : x.l = y.l := (lev x).symm.trans ((congrArg h he).trans (lev y))
    apply Pt.ext eq
    have a := inc x y eq
    have b := inc y x eq.symm
    omega
  have surj : Function.Surjective f := by
    intro i
    have mem : i ∈ row h (h i) := mem_row.mpr rfl
    obtain ⟨k,hk⟩ := ((row h (h i)).orderIsoOfFin rfl).surjective ⟨i,mem⟩
    exact ⟨⟨h i,k.val,k.isLt⟩, congrArg Subtype.val hk⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,lev,inc⟩

theorem rank (e : Pt s ≃ Fin n)
    (he : ∀ x y, x.l = y.l → (e x < e y ↔ x.k < y.k)) (i : Fin n) :
    (univ.filter (fun j => (e.symm j).l = (e.symm i).l ∧ j < i)).card = (e.symm i).k := by
  rw [← card_range (e.symm i).k]
  apply card_bij (fun j _ => (e.symm j).k)
  · intro j hj
    obtain ⟨_,hl,hlt⟩ := mem_filter.mp hj
    exact mem_range.mpr ((he _ _ hl).mp (by simpa))
  · intro j hj k hk heq
    apply e.symm.injective
    exact Pt.ext (((mem_filter.mp hj).2.1).trans ((mem_filter.mp hk).2.1).symm) heq
  · intro k hk
    have hlt := mem_range.mp hk
    let x : Pt s := ⟨(e.symm i).l,k,hlt.trans (e.symm i).lt⟩
    have h : e x < e (e.symm i) := (he x (e.symm i) rfl).mpr hlt
    rw [Equiv.apply_symm_apply] at h
    exact ⟨e x, mem_filter.mpr ⟨mem_univ _,by rw [Equiv.symm_apply_apply]; exact ⟨rfl,h⟩⟩,
      by rw [Equiv.symm_apply_apply]⟩

theorem label_unique {e f : Pt s ≃ Fin n}
    (he : ∀ x y, x.l = y.l → (e x < e y ↔ x.k < y.k))
    (hf : ∀ x y, x.l = y.l → (f x < f y ↔ x.k < y.k))
    (hh : (fun i => (e.symm i).l) = fun i => (f.symm i).l) : e = f := by
  suffices e.symm = f.symm by simpa using congrArg Equiv.symm this
  have eq (i) : (e.symm i).l = (f.symm i).l := congrFun hh i
  ext i
  · exact eq i
  · rw [← rank e he, ← rank f hf]
    simp only [eq]

/-- Comparisons determine an enumeration by the finite initial segment. -/
theorem enum_unique {α : Type} {e f : α ≃ Fin n}
    (hh : ∀ x y, e x < e y ↔ f x < f y) : e = f := by
  ext x
  have eq : (Iio (e x)).map (e.symm.trans f).toEmbedding = Iio (f x) := by
    ext z
    obtain ⟨y,rfl⟩ := f.surjective z
    simp [mem_map, Equiv.symm_apply_eq, hh]
  simpa using congrArg Finset.card eq

theorem order_unique {c : Bool} {e f : Pt P.s ≃ Fin n}
    (he : OrderSpec P c e) (hf : OrderSpec P c f) : e = f := by
  have aux (x y : Pt P.s) (h : x.l < y.l) : e y < e x ↔ f y < f x := by
    by_cases h1 : x.l + 1 = y.l
    · rw [he.gap x y h1,hf.gap x y h1]
    have hx := he.far x y (by omega)
    have hy := hf.far x y (by omega)
    omega
  apply enum_unique
  intro x y
  rcases lt_trichotomy x.l y.l with h|h|h
  · have hne : x ≠ y := fun eq => h.ne (congrArg Pt.l eq)
    have := e.injective.ne hne
    have := f.injective.ne hne
    have := aux x y h
    omega
  · rw [he.same _ _ h,hf.same _ _ h]
  · exact aux _ _ h

theorem rep_unique (hp : Rep P p) (hq : Rep P q) : p = q := by
  obtain ⟨e,hx,hy⟩ := hp
  obtain ⟨f,gx,gy⟩ := hq
  have eq := order_unique hx gx
  subst f
  have hh := order_unique hy gy
  apply Equiv.ext
  intro i
  obtain ⟨x,rfl⟩ := e.surjective i
  exact DFunLike.congr_fun hh x

end Labels
end BoxTwo
