import OddBox12.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
Concrete realizations. Every position and value below is zero-based.
The increasing-pair relation is calculated before taking its covers.
-/
namespace OddBox12

namespace Construction
variable {n : ℕ}

private theorem realize (f : ℕ → ℕ) (R : ℕ → ℕ → Prop)
    (hbound : ∀ u, u < n → f u < n)
    (hp : ∀ u v, u < v → v < n → f u ≠ f v ∧ (f u < f v ↔ R u v)) :
    ∃ p : Equiv.Perm (Fin n), (∀ u, (p u).val = f u.val) ∧
      ∀ u v, u < v → (p u < p v ↔ R u.val v.val) := by
  let g : Fin n → Fin n := fun u => ⟨f u.val, hbound _ u.isLt⟩
  have inj : Function.Injective g := by
    intro u v e
    have e' : f u.val = f v.val := congrArg Fin.val e
    rcases lt_trichotomy u v with huv | huv | huv
    · exact ((hp _ _ huv v.isLt).1 e').elim
    · exact huv
    · exact ((hp _ _ huv u.isLt).1 e'.symm).elim
  exact ⟨Equiv.ofBijective g inj.bijective_of_finite, fun _ => rfl,
    fun u v huv => (hp u.val v.val huv v.isLt).2⟩

private def cross (A : Finset (Fin n)) (x y u v : Fin n) : Prop :=
  (u ∈ A ∧ v ∉ A ∧ (u ≠ x ∨ v ≠ y)) ∨ (v ∈ A ∧ u ∉ A ∧ (v ≠ x ∨ u ≠ y))

private theorem mkFrame (p : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (x y : Fin n)
    (hx : x ∈ A) (hy : y ∉ A)
    (hc : ∀ u v, u < v → (Cov p u v ↔ cross A x y u v)) :
    Frame p A Aᶜ x y := by
  refine ⟨fun _ => Finset.mem_compl, hx, Finset.mem_compl.mpr hy, ?_⟩
  intro u v
  simp only [Finset.mem_compl]
  rcases lt_trichotomy u v with h | rfl | h
  · have h' : ¬Cov p v u := fun c => (not_lt_of_ge h.le) c.1
    rw [or_iff_left h']
    exact hc _ _ h
  · simp [Cov]
    exact fun h h' => (h' h).elim
  · have h' : ¬Cov p u v := fun c => (not_lt_of_ge h.le) c.1
    rw [or_iff_right h', hc _ _ h, cross, or_comm]
    
/-! The position blocks are [0,b), {b}, (b,z], (z,t), {t}, (t,n).
The value order interchanges the two distinguished entries and places
them next to one another between the two central decreasing blocks. -/

private def gapVal (n b z t u : ℕ) : ℕ :=
  if u < b then b - 1 - u
  else if u = b then z + 1
  else if u ≤ z then b + z - u
  else if u < t then t + z + 1 - u
  else if u = t then z
  else t + n - u

private def gapUp (b z t u v : ℕ) : Prop :=
  (u < b ∧ b ≤ v) ∨
  (b ≤ u ∧ u ≤ z ∧ z < v ∧ (u ≠ b ∨ v ≠ t)) ∨
  (z < u ∧ u ≤ t ∧ t < v)

set_option maxHeartbeats 2000000 in
private theorem gapPairs (n b z t : ℕ) (hb : b ≤ z) (hz : z < t) :
    ∀ u v, u < v → v < n →
      gapVal n b z t u ≠ gapVal n b z t v ∧
      (gapVal n b z t u < gapVal n b z t v ↔ gapUp b z t u v) := by
  intro u v huv hv
  unfold gapUp gapVal
  split_ifs <;> omega

set_option maxHeartbeats 1500000 in
private theorem gapFrame (p : Equiv.Perm (Fin n)) (b z t : Fin n)
    (hb : b ≤ z) (hz : z < t) (hside : b.val = 0 ∨ t.val + 1 = n)
    (ha : b.val = 0 ∨ b < z) (hd : t.val + 1 = n ∨ z.val + 1 < t.val)
    (hp : ∀ u v, u < v → (p u < p v ↔ gapUp b z t u.val v.val)) :
    Frame p (Finset.Icc b z ∪ Finset.Ioi t) (Finset.Icc b z ∪ Finset.Ioi t)ᶜ b t := by
  apply mkFrame
  · simp [hb]
  · simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioi]
    omega
  intro u v huv
  simp only [cross, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioi]
  constructor
  · rintro ⟨_, huv', h⟩
    have hup := (hp _ _ huv).mp huv'
    unfold gapUp at hup
    by_cases h₁ : u < b ∧ z < v
    · let k : Fin n := ⟨b.val + 1, by omega⟩
      have hk : k.val = b.val + 1 := rfl
      have hu : u < k := by omega
      have hv : k < v := by omega
      exact (h k hu hv ((hp u k hu).mpr (by unfold gapUp; omega))
        ((hp k v hv).mpr (by unfold gapUp; omega))).elim
    by_cases h₂ : u ≤ z ∧ t < v
    · let k : Fin n := ⟨z.val + 1, by omega⟩
      have hk : k.val = z.val + 1 := rfl
      have hu : u < k := by omega
      have hv : k < v := by omega
      exact (h k hu hv ((hp u k hu).mpr (by unfold gapUp; omega))
        ((hp k v hv).mpr (by unfold gapUp; omega))).elim
    omega
  · intro h
    refine ⟨huv, (hp _ _ huv).mpr (by unfold gapUp; omega), ?_⟩
    intro k huk hkv h₁ h₂
    have hk₁ := (hp _ _ huk).mp h₁
    have hk₂ := (hp _ _ hkv).mp h₂
    unfold gapUp at hk₁ hk₂
    omega

end Construction

open Construction

/-- Realize an incomparable hole with consecutive values. -/
theorem makeGap (m l i j : ℕ) (hm : 3 ≤ m) (hl : 3 ≤ l)
    (hi : i < l) (hj : j < m) (hz : i = 0 ∨ j = 0) :
    ∃ (p : Equiv.Perm (Fin (m+l))) (A B : Finset (Fin (m+l))) (x y : Fin (m+l)),
    Frame p A B x y ∧ A.card = m ∧ B.card = l ∧ x.val = i ∧
      y.val + j + 1 = m+l ∧ (p y).val + 1 = (p x).val := by
  let b : Fin (m+l) := ⟨i, by omega⟩
  let z : Fin (m+l) := ⟨i + m - 1 - j, by omega⟩
  let t : Fin (m+l) := ⟨m + l - 1 - j, by omega⟩
  have eb : b.val = i := rfl
  have ez : z.val = i + m - 1 - j := rfl
  have et : t.val = m + l - 1 - j := rfl
  have hb : b ≤ z := by omega
  have hzt : z < t := by omega
  obtain ⟨p, hval, hp⟩ := realize (n := m+l) (gapVal (m+l) b z t) (gapUp b z t)
    (by intro u hu; unfold gapVal; split_ifs <;> omega)
    (gapPairs _ _ _ _ hb hzt)
  let A := Finset.Icc b z ∪ Finset.Ioi t
  have hdis : Disjoint (Finset.Icc b z) (Finset.Ioi t) := by
    simp only [Finset.disjoint_left, Finset.mem_Icc, Finset.mem_Ioi]
    intro k
    omega
  have hcard : A.card = m := by
    unfold A
    rw [Finset.card_union_of_disjoint hdis, Fin.card_Icc, Fin.card_Ioi]
    omega
  refine ⟨p, A, Aᶜ, b, t, gapFrame p b z t hb hzt (by omega) (by omega) (by omega) hp,
    hcard, ?_, eb, by omega, ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin, hcard]
    omega
  · rw [hval, hval]
    unfold gapVal
    split_ifs <;> omega

namespace Construction
variable {n : ℕ}

/-! Four decreasing blocks. Only the end blocks are singletons. -/

private def chainVal (t y u : ℕ) : ℕ :=
  if u = 0 then 0
  else if u ≤ t then t + 1 - u
  else if u < y then t + y - u
  else y

private def chainUp (t y u v : ℕ) : Prop :=
  u = 0 ∨ (u ≤ t ∧ t < v) ∨ v = y

private theorem chainPairs (t y : ℕ) (ht : t < y) :
    ∀ u v, u < v → v < y + 1 →
      chainVal t y u ≠ chainVal t y v ∧
      (chainVal t y u < chainVal t y v ↔ chainUp t y u v) := by
  intro u v huv hv
  unfold chainUp chainVal
  split_ifs <;> omega

private theorem chainFrame (p : Equiv.Perm (Fin n)) (x t y : Fin n)
    (hx : x.val = 0) (hy : y.val + 1 = n) (ht : x < t) (ha : t.val + 1 < y.val)
    (hp : ∀ u v, u < v → (p u < p v ↔ chainUp t y u.val v.val)) :
    Frame p ({x} ∪ Finset.Ioo t y) ({x} ∪ Finset.Ioo t y)ᶜ x y := by
  apply mkFrame
  · simp
  · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
    omega
  intro u v huv
  simp only [cross, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
  constructor
  · rintro ⟨_, huv', h⟩
    have hup := (hp _ _ huv).mp huv'
    unfold chainUp at hup
    by_cases h₁ : u = x ∧ t < v
    · have hu : u < t := by omega
      have hv := h₁.2
      exact (h t hu hv ((hp u t hu).mpr (by unfold chainUp; omega))
        ((hp t v hv).mpr (by unfold chainUp; omega))).elim
    by_cases h₂ : u ≤ t ∧ v = y
    · let k : Fin n := ⟨t.val + 1, by omega⟩
      have hk : k.val = t.val + 1 := rfl
      have hu : u < k := by omega
      have hv : k < v := by omega
      exact (h k hu hv ((hp u k hu).mpr (by unfold chainUp; omega))
        ((hp k v hv).mpr (by unfold chainUp; omega))).elim
    omega
  · intro h
    refine ⟨huv, (hp _ _ huv).mpr (by unfold chainUp; omega), ?_⟩
    intro k huk hkv h₁ h₂
    have hk₁ := (hp _ _ huk).mp h₁
    have hk₂ := (hp _ _ hkv).mp h₂
    unfold chainUp at hk₁ hk₂
    omega

end Construction

/-- Realize a comparable hole by a chain of four decreasing blocks. -/
theorem makeChain (m l : ℕ) (hm : 3 ≤ m) (hl : 3 ≤ l) :
    ∃ (p : Equiv.Perm (Fin (m+l))) (A B : Finset (Fin (m+l))) (x y : Fin (m+l)),
    Frame p A B x y ∧ A.card = m ∧ B.card = l ∧ x < y ∧ p x < p y := by
  let x : Fin (m+l) := ⟨0, by omega⟩
  let t : Fin (m+l) := ⟨l - 1, by omega⟩
  let y : Fin (m+l) := ⟨m + l - 1, by omega⟩
  have ex : x.val = 0 := rfl
  have et : t.val = l - 1 := rfl
  have ey : y.val + 1 = m+l := by dsimp [y]; omega
  have hxy : x < y := by omega
  obtain ⟨p, _, hp⟩ := realize (n := m+l) (chainVal t y) (chainUp t y)
    (by intro u hu; unfold chainVal; split_ifs <;> omega)
    (fun u v huv hv => chainPairs t y (by omega) u v huv (by omega))
  let A : Finset (Fin (m+l)) := {x} ∪ Finset.Ioo t y
  have hdis : Disjoint ({x} : Finset (Fin (m+l))) (Finset.Ioo t y) := by
    simp only [Finset.disjoint_left, Finset.mem_singleton, Finset.mem_Ioo]
    intro k
    omega
  have hcard : A.card = m := by
    unfold A
    rw [Finset.card_union_of_disjoint hdis, Finset.card_singleton, Fin.card_Ioo]
    omega
  refine ⟨p, A, Aᶜ, x, y, chainFrame p x t y ex ey (by omega) (by omega) hp,
    hcard, ?_, hxy, (hp _ _ hxy).mpr (Or.inl ex)⟩
  rw [Finset.card_compl, Fintype.card_fin, hcard]
  omega

end OddBox12

