import OddBox12.Basic
import Mathlib.Order.Interval.Finset.Fin

/-! The directed cover relation determines the entire permutation.
The two orders can be interchanged by passing to the inverse. -/
namespace OddBox12
open Finset
variable {n : ℕ} {p q : Equiv.Perm (Fin n)} {A B C D : Finset (Fin n)} {x y : Fin n}

theorem first_cov (p : Equiv.Perm (Fin n)) {i j : Fin n} (h : i < j) (k : p i < p j) :
    ∃ t, Cov p i t ∧ (t = j ∨ (t < j ∧ p t < p j)) := by
  let s := univ.filter (fun z => i < z ∧ p i < p z ∧ p z ≤ p j)
  have hj : j ∈ s := mem_filter.mpr ⟨mem_univ _, h, k, le_rfl⟩
  let t := s.min' ⟨j, hj⟩
  have ht : t ∈ s := min'_mem _ _
  obtain ⟨_, hit, hpt, htj⟩ := mem_filter.mp ht
  refine ⟨t, ⟨hit, hpt, ?_⟩, ?_⟩
  · intro a hia hat hpia hpat
    have ha : a ∈ s := mem_filter.mpr ⟨mem_univ _, hia, hpia, (hpat.trans_le htj).le⟩
    exact hat.not_ge (min'_le _ _ ha)
  · have le : t ≤ j := min'_le _ _ hj
    rcases le.eq_or_lt with e | e
    · exact .inl e
    · exact .inr ⟨e, lt_of_le_of_ne htj (p.injective.ne e.ne)⟩

private theorem compare_of_cov (h : ∀ i j, Cov p i j → Cov q i j)
    (i j : Fin n) (hij : i < j) (hp : p i < p j) : q i < q j := by
  obtain ⟨t, ht, h'⟩ := first_cov p hij hp
  have hk := (h i t ht).2.1
  rcases h' with rfl | ⟨htj, hptj⟩
  · exact hk
  · exact hk.trans (compare_of_cov h t j htj hptj)
termination_by j.val - i.val
decreasing_by have := ht.1; omega

theorem perm_of_cov (h : ∀ i j, Cov p i j ↔ Cov q i j) : p = q := by
  have c : ∀ i j, p i < p j ↔ q i < q j := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ⟨compare_of_cov (fun a b => (h a b).mp) i j hij,
        compare_of_cov (fun a b => (h a b).mpr) i j hij⟩
    · simp
    · have a := compare_of_cov (fun a b => (h a b).mp) j i hji
      have b := compare_of_cov (fun a b => (h a b).mpr) j i hji
      have := p.injective.ne hji.ne
      have := q.injective.ne hji.ne
      omega
  ext i
  have eq : (Iio (p i)).map (p.symm.trans q).toEmbedding = Iio (q i) := by
    ext z
    obtain ⟨j, rfl⟩ := q.surjective z
    simp [mem_map, Equiv.symm_apply_eq, c]
  have e := congrArg Finset.card eq
  simpa using e

theorem Frame.swap (f : Frame p A B x y) : Frame p B A y x := by
  refine ⟨fun i => by rw [f.part]; simp, f.right, f.left, ?_⟩
  intro i j
  rw [f.edges]
  tauto

theorem Frame.cross (f : Frame p A B x y) {i j : Fin n} (hi : i ∈ A) (hj : j ∈ B)
    (hne : i ≠ x ∨ j ≠ y) : Cov p i j ∨ Cov p j i :=
  (f.edges i j).mpr (.inl ⟨hi, hj, hne⟩)

theorem Frame.excl (f : Frame p A B x y) {i j : Fin n} (hi : i ∈ A) (hj : j ∈ B) :
    i ≠ j := by rintro rfl; exact (f.part _).mp hj hi

theorem Frame.side (f : Frame p A B x y) (i : Fin n) : i ∈ A ∨ i ∈ B := by
  rw [f.part]
  exact em _

theorem frame_unique (f : Frame p A B x y) (g : Frame q A D x y) : p = q := by
  apply perm_of_cov
  intro i j
  have t : Cov p i j ∨ Cov p j i ↔ Cov q i j ∨ Cov q j i := by
    rw [f.edges, g.edges, f.part, f.part, g.part, g.part]
  constructor
  · intro h
    exact (t.mp (.inl h)).resolve_right fun a => h.1.asymm a.1
  · intro h
    exact (t.mpr (.inl h)).resolve_right fun a => h.1.asymm a.1

theorem cov_inverse (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    Cov p.symm (p i) (p j) ↔ Cov p i j := by
  simp only [Cov, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨k,h,t⟩
    refine ⟨h,k, fun a ha hb u v => t (p a) u v ?_ ?_⟩ <;> simpa
  · rintro ⟨h,k,t⟩
    refine ⟨k,h, fun a ha hb u v => t (p.symm a) u v ?_ ?_⟩ <;> simpa

theorem Frame.inverse (f : Frame p A B x y) :
    Frame p.symm (A.map p.toEmbedding) (B.map p.toEmbedding) (p x) (p y) := by
  constructor
  · intro i
    obtain ⟨j, rfl⟩ := p.surjective i
    simpa using f.part j
  · exact mem_map_of_mem _ f.left
  · exact mem_map_of_mem _ f.right
  · intro i j
    obtain ⟨a, rfl⟩ := p.surjective i
    obtain ⟨b, rfl⟩ := p.surjective j
    simp [cov_inverse, f.edges]

end OddBox12
