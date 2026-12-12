import BoxTwo.Profile
namespace BoxTwo
open Finset

@[ext] structure Pt (s : ℕ → ℕ) where
  l : ℕ
  k : ℕ
  lt : k < s l
  deriving DecidableEq

variable {s : ℕ → ℕ} {P : Profile} {n r : ℕ}

def idx (c : Bool) (x : Pt s) : ℕ := if c then s x.l - 1 - x.k else x.k

theorem idx_lt (c : Bool) (x : Pt s) : idx c x < s x.l := by
  unfold idx
  have := x.lt
  split <;> omega

def cell (c : Bool) (x y : Pt s) : Cell := (x.l, c, s x.l - 1 - idx c x, idx c y)

structure OrderSpec (P : Profile) (c : Bool) (e : Pt P.s ≃ Fin n) : Prop where
  same : ∀ x y, x.l = y.l → (e x < e y ↔ idx c x < idx c y)
  far : ∀ x y, x.l + 2 ≤ y.l → e x < e y
  gap : ∀ x y, x.l + 1 = y.l → (e y < e x ↔ cell c x y ∈ P.gaps)

structure Bounds (P : Profile) : Prop where
  mid : P.gaps.card < P.s 1
  mid' : 0 < P.s 3 → P.gaps.card < P.s 2

def Rep (P : Profile) (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ e : Pt P.s ≃ Fin n, OrderSpec P false e ∧ OrderSpec P true (e.trans p)

theorem level_le (stop : ∀ i, 4 ≤ i → s i = 0) (x : Pt s) : x.l ≤ 3 := by
  have := x.lt
  by_contra h
  rw [stop x.l (by omega)] at this
  omega

private def points (s : ℕ → ℕ) := (range 4).sigma (fun i => range (s i))

theorem ptEquiv (stop : ∀ i, 4 ≤ i → s i = 0) (hn : mass s = n) :
    Nonempty (Pt s ≃ Fin n) := by
  let e : Pt s ≃ ↥(points s) := {
    toFun x := ⟨⟨x.l,x.k⟩, mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (level_le stop x)),
      mem_range.mpr x.lt⟩⟩
    invFun x := ⟨x.val.1,x.val.2,mem_range.mp (mem_sigma.mp x.property).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have he : (points s).card = n := by
    simp only [points,card_sigma,card_range]
    simpa [sum_range_succ, mass] using hn
  exact ⟨e.trans (equivFinOfCardEq he)⟩

end BoxTwo
