import OddBox12.Order

namespace OddBox12
variable {n : ℕ} {p q : Equiv.Perm (Fin n)}
  {A B C D : Finset (Fin n)} {x y u v : Fin n}

/- The two endpoints of a directed two-edge path force every common
   neighbor to lie strictly between them in both orders. -/
private theorem middle_of_path {a b c d : Fin n}
    (ab : Cov p a b) (bc : Cov p b c)
    (ad : Cov p a d ∨ Cov p d a) (dc : Cov p d c ∨ Cov p c d) :
    Cov p a d ∧ Cov p d c := by
  rcases ad with ad | da <;> rcases dc with dc | cd
  · exact ⟨ad, dc⟩
  · exact False.elim (ad.2.2 c (ab.1.trans bc.1) cd.1 (ab.2.1.trans bc.2.1) cd.2.1)
  · exact False.elim (dc.2.2 a da.1 (ab.1.trans bc.1) da.2.1 (ab.2.1.trans bc.2.1))
  · exact False.elim ((ab.1.trans bc.1).not_gt (cd.1.trans da.1))

private theorem chain_path (f : Frame p A B x y) (h : x < y) (k : p x < p y) :
    ∃ b a, b ∈ B ∧ b ≠ y ∧ a ∈ A ∧ a ≠ x ∧ Cov p x b ∧ Cov p b a ∧ Cov p a y := by
  have nx : x ∉ B := fun hx => (f.part x).mp hx f.left
  obtain ⟨b, xb, by₁⟩ := first_cov p h k
  have hb : b ∈ B ∧ b ≠ y := by
    rcases (f.edges x b).mp (.inl xb) with ⟨_, hb, ne⟩ | ⟨_, hx, _⟩
    · exact ⟨hb, ne.resolve_left (not_not.mpr rfl)⟩
    · exact False.elim (nx hx)
  obtain ⟨bly, pbly⟩ := by₁.resolve_left hb.2
  obtain ⟨a, ba, ay⟩ := first_cov p bly pbly
  have ha : a ∈ A := by
    rcases (f.edges b a).mp (.inl ba) with ⟨hb', _⟩ | ⟨ha, _⟩
    · exact False.elim ((f.part b).mp hb.1 hb')
    · exact ha
  have na : a ≠ x := (xb.1.trans ba.1).ne'
  have aly := (ay.resolve_left (f.excl ha f.right)).1
  refine ⟨b, a, hb.1, hb.2, ha, na, xb, ba, ?_⟩
  exact (f.cross ha f.right (.inl na)).resolve_right
    (fun ya => aly.not_gt ya.1)

/- Along a comparable missing pair the position order is
   x, all of B except y, all of A except x, y. -/
private theorem chain_order (f : Frame p A B x y)
    (path : ∃ b a, b ∈ B ∧ b ≠ y ∧ a ∈ A ∧ a ≠ x ∧ Cov p x b ∧ Cov p b a ∧ Cov p a y) :
    (∀ i, x ≤ i ∧ i ≤ y) ∧
    (∀ i j, i ∈ A → i ≠ x → j ∈ B → j ≠ y → j < i) := by
  obtain ⟨b, a, hb, nb, ha, na, xb, ba, ay⟩ := path
  have insideA (i) (hi : i ∈ A) (ni : i ≠ x) : Cov p b i ∧ Cov p i y :=
    middle_of_path ba ay
      (f.cross hi hb (.inl ni)).symm
      (f.cross hi f.right (.inl ni))
  have insideB (i j) (hi : i ∈ A) (ni : i ≠ x) (hj : j ∈ B) (nj : j ≠ y) :
      Cov p x j ∧ Cov p j i :=
    middle_of_path xb (insideA i hi ni).1
      (f.cross f.left hj (.inr nj))
      (f.cross hi hj (.inl ni)).symm
  refine ⟨?_, fun i j hi ni hj nj => (insideB i j hi ni hj nj).2.1⟩
  intro i
  have xy := (xb.1.trans ba.1).trans ay.1
  by_cases hi : i ∈ A
  · by_cases ni : i = x
    · subst i
      exact ⟨le_rfl, xy.le⟩
    obtain ⟨bi, iy⟩ := insideA i hi ni
    exact ⟨(xb.1.trans bi.1).le, iy.1.le⟩
  · by_cases ni : i = y
    · subst i
      exact ⟨xy.le, le_rfl⟩
    obtain ⟨xi, ia⟩ := insideB a i ha na ((f.part i).mpr hi) ni
    exact ⟨xi.1.le, (ia.1.trans ay.1).le⟩

private theorem chain_sets (f : Frame p A B x y) (g : Frame q C D x y)
    (hc : A.card = C.card)
    (s : ∀ i j, i ∈ A → i ≠ x → j ∈ B → j ≠ y → j < i)
    (t : ∀ i j, i ∈ C → i ≠ x → j ∈ D → j ≠ y → j < i) : A = C := by
  apply Finset.eq_of_subset_of_card_le _ hc.ge
  intro i hi
  by_contra ni
  have ns : ¬ C ⊆ A := by
    intro sub
    have e := Finset.eq_of_subset_of_card_le sub hc.le
    exact ni (e.symm ▸ hi)
  obtain ⟨j, hj, nj⟩ := Finset.not_subset.mp ns
  have ix : i ≠ x := fun eq => ni (eq.symm ▸ g.left)
  have jx : j ≠ x := fun eq => nj (eq.symm ▸ f.left)
  have iy := f.excl hi f.right
  have jy := g.excl hj g.right
  exact (s i j hi ix ((f.part j).mpr nj) jy).not_gt (t j i hj jx ((g.part i).mpr ni) iy)

/-- In the comparable case, the size of the part containing the earlier
    missing endpoint determines the permutation. -/
theorem chain_unique (f : Frame p A B x y) (g : Frame q C D u v)
    (h : x < y) (h' : u < v) (k : p x < p y) (k' : q u < q v)
    (hc : A.card = C.card) : p = q := by
  obtain ⟨bf, sf⟩ := chain_order f (chain_path f h k)
  obtain ⟨bg, sg⟩ := chain_order g (chain_path g h' k')
  have xu : x = u := le_antisymm (bf u).1 (bg x).1
  have yv : y = v := le_antisymm (bg y).2 (bf v).2
  subst u v
  have eq := chain_sets f g hc sf sg
  subst C
  exact frame_unique f g

end OddBox12
