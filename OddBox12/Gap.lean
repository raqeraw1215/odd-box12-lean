import OddBox12.Order

/-! When the exceptional pair is an inversion, exactly one order has
the two endpoints consecutive. We study the order with the wider gap. -/
namespace OddBox12
open Finset

variable {n : ℕ} {p q : Equiv.Perm (Fin n)} {A B C D : Finset (Fin n)}
  {x y a b z t : Fin n}

theorem Frame.dir (f : Frame p A B x y) (ha : a ∈ A) (hb : b ∈ B)
    (ne : a ≠ x ∨ b ≠ y) (h : a < b) : Cov p a b :=
  (f.cross ha hb ne).resolve_right fun e => h.asymm e.1

theorem Frame.dirVal (f : Frame p A B x y) (ha : a ∈ A) (hb : b ∈ B)
    (ne : a ≠ x ∨ b ≠ y) (h : p a < p b) : Cov p a b :=
  (f.cross ha hb ne).resolve_right fun e => h.asymm e.2.1

private theorem other {S : Finset (Fin n)} (hs : 2 ≤ S.card) (i : Fin n) :
    ∃ j ∈ S, j ≠ i := by
  by_contra! h
  have sub : S ⊆ {i} := fun j hj => mem_singleton.mpr (h j hj)
  have := card_le_card sub
  rw [card_singleton] at this
  omega

private theorem noTwoA (f : Frame p A B x y) (hl : 2 ≤ B.card)
    (ha : a ∈ A) (ht : t ∈ A) (hxa : x < a) (hay : a < y)
    (hyt : p y < p t) (htx : p t < p x) : False := by
  have cay := f.dir ha f.right (.inl hxa.ne') hay
  have cyt := f.swap.dirVal f.right ht (.inr (fun e => htx.ne (congrArg p e))) hyt
  obtain ⟨b,hb,ne⟩ := other hl y
  rcases (f.cross f.left hb (.inr ne)) with cxb | cbx
  · have ctb := f.dirVal ht hb (.inr ne) (htx.trans cxb.2.1)
    have cab := f.dir ha hb (.inr ne) (hay.trans (cyt.1.trans ctb.1))
    exact cab.2.2 y hay (cyt.1.trans ctb.1) cay.2.1 (hyt.trans ctb.2.1)
  · have cba := f.swap.dir hb ha (.inl ne) (cbx.1.trans hxa)
    have cbt := f.swap.dir hb ht (.inl ne) (cba.1.trans (hay.trans cyt.1))
    exact cbt.2.2 a cba.1 (hay.trans cyt.1) cba.2.1 (cay.2.1.trans hyt)

theorem Frame.noTwo (f : Frame p A B x y) (hm : 2 ≤ A.card) (hl : 2 ≤ B.card)
    (hxz : x < z) (hzy : z < y) (hyt : p y < p t) (htx : p t < p x) : False := by
  rcases f.side z with hz | hz <;> rcases f.side t with ht | ht
  · exact noTwoA f hl hz ht hxz hzy hyt htx
  · have et : t ≠ y := fun e => hyt.ne' (congrArg p e)
    have c := f.swap.dirVal ht f.left (.inl et) htx
    have d := f.dir hz f.right (.inl hxz.ne') hzy
    exact (f.swap.dir ht hz (.inl et) (c.1.trans hxz)).2.1.asymm (d.2.1.trans hyt)
  · have et : t ≠ x := fun e => htx.ne (congrArg p e)
    have c := f.swap.dirVal f.right ht (.inr et) hyt
    have d := f.dir f.left hz (.inr hzy.ne) hxz
    exact (f.swap.dir hz ht (.inr et) (hzy.trans c.1)).2.1.asymm (htx.trans d.2.1)
  · exact noTwoA f.inverse.swap (by simpa) (mem_map_of_mem _ ht) (mem_map_of_mem _ hz)
      hyt htx (by simpa) (by simpa)

theorem Frame.oneConsecutive (f : Frame p A B x y) (hm : 2 ≤ A.card) (hl : 2 ≤ B.card)
    (h : x < y) (k : p y < p x) : (p y).val + 1 = (p x).val ∨ x.val + 1 = y.val := by
  by_contra! he
  let z : Fin n := ⟨x.val + 1, by omega⟩
  obtain ⟨t, et⟩ := p.surjective ⟨(p y).val + 1, by omega⟩
  exact f.noTwo (z := z) (t := t) hm hl (by simp [z, Fin.lt_def])
    (by change x.val + 1 < y.val; omega) (by rw [et]; exact Nat.lt_succ_self _)
    (by rw [et]; change (p y).val + 1 < (p x).val; omega)

theorem Frame.gapOrder (f : Frame p A B x y) (e : (p y).val + 1 = (p x).val) :
    x < y := by
  rcases lt_or_gt_of_ne (f.excl f.left f.right) with h | h
  · exact h
  have cyx : Cov p y x := ⟨h, by omega, fun i _ _ h₁ h₂ => by omega⟩
  rcases (f.edges x y).mp (.inr cyx) with h' | h'
  · simp at h'
  · exact (f.excl h'.1 f.right rfl).elim

theorem Frame.gapMin (f : Frame p A B x y) (e : (p y).val + 1 = (p x).val)
    (ha : a ∈ A) : x ≤ a := by
  by_contra! h
  have ay := f.dir ha f.right (.inl h.ne) (h.trans (f.gapOrder e))
  have hpa : p a < p x := ay.2.1.trans (by omega)
  obtain ⟨b, ab, hb⟩ := first_cov p h hpa
  rcases (f.edges a b).mp (.inl ab) with ⟨_,hB,_⟩ | ⟨_,hB,_⟩
  · have bx := hb.resolve_left (f.excl f.left hB).symm
    have nby := (bx.1.trans (f.gapOrder e)).ne
    have := p.injective.ne nby
    exact ay.2.2 b ab.1 (bx.1.trans (f.gapOrder e)) ab.2.1 (by omega)
  · exact f.excl ha hB rfl

theorem Frame.gapMax (f : Frame p A B x y) (e : (p y).val + 1 = (p x).val)
    (hb : b ∈ B) : b ≤ y := by
  by_contra! h
  have xb := f.dir f.left hb (.inr h.ne') ((f.gapOrder e).trans h)
  have hpb : p y < p b := lt_trans (by omega) xb.2.1
  obtain ⟨a, ya, ha⟩ := first_cov p h hpb
  rcases (f.edges y a).mp (.inl ya) with ⟨hA,_,_⟩ | ⟨hA,_,_⟩
  · exact f.excl hA f.right rfl
  · have ab := ha.resolve_left (f.excl hA hb)
    have nax := ((f.gapOrder e).trans ya.1).ne'
    have := p.injective.ne nax
    have := ya.2.1
    exact xb.2.2 a ((f.gapOrder e).trans ya.1) ab.1 (by omega) ab.2

theorem Frame.gapSides (f : Frame p A B x y) (e : (p y).val + 1 = (p x).val) :
    x.val = 0 ∨ y.val + 1 = n := by
  by_contra! he
  let b : Fin n := ⟨0, by omega⟩
  let a : Fin n := ⟨n-1, by omega⟩
  have h : b < x := by change 0 < x.val; omega
  have k : y < a := by change y.val < n-1; omega
  have hb := (f.side b).resolve_left fun t => h.not_ge (f.gapMin e t)
  have ha := (f.side a).resolve_right fun t => k.not_ge (f.gapMax e t)
  have xy := f.gapOrder e
  have bx := f.swap.dir hb f.left (.inl (h.trans xy).ne) h
  have ya := f.swap.dir f.right ha (.inr (xy.trans k).ne') k
  have ba := f.swap.dir hb ha (.inl (h.trans xy).ne) (h.trans (xy.trans k))
  have := p.injective.ne (xy.trans k).ne
  have := ya.2.1
  exact ba.2.2 x h (xy.trans k) bx.2.1 (by omega)

theorem Frame.gapBounds (f : Frame p A B x y) (e : (p y).val + 1 = (p x).val) :
    x.val < B.card ∧ n - 1 - y.val < A.card := by
  have h := f.gapOrder e
  have s : Iio x ⊆ B.erase y := by
    intro b hb
    have bx := mem_Iio.mp hb
    exact mem_erase.mpr ⟨(bx.trans h).ne, (f.part _).mpr fun t => bx.not_ge (f.gapMin e t)⟩
  have t : Ioi y ⊆ A.erase x := by
    intro a ha
    have ya := mem_Ioi.mp ha
    exact mem_erase.mpr ⟨(h.trans ya).ne', (f.side a).resolve_right
      fun w => ya.not_ge (f.gapMax e w)⟩
  have i := lt_of_le_of_lt (card_le_card s) (card_erase_lt_of_mem f.right)
  have j := lt_of_le_of_lt (card_le_card t) (card_erase_lt_of_mem f.left)
  simpa using And.intro i j

theorem Frame.gapWide (f : Frame p A B x y) (e : (p y).val + 1 = (p x).val)
    (hm : 2 ≤ A.card) (hl : 2 ≤ B.card) (hn : A.card + B.card = n) :
    x.val + 1 < y.val := by
  have := f.gapBounds e
  have := f.gapSides e
  omega

private theorem middle (f : Frame p A B x y) (e : (p y).val + 1 = (p x).val)
    (ha : a ∈ A) (hb : b ∈ B) (hay : a < y) (hxb : x < b) : a < b := by
  rcases lt_or_gt_of_ne (f.excl ha hb) with h | h
  · exact h
  have h₁ := (f.dir f.left hb (.inr (h.trans hay).ne) hxb).2.1
  have h₂ := (f.swap.dir hb ha (.inl (h.trans hay).ne) h).2.1
  have h₃ := (f.dir ha f.right (.inl (hxb.trans h).ne') hay).2.1
  omega

theorem gap_unique (f : Frame p A B x y) (g : Frame q C D x y)
    (e : (p y).val + 1 = (p x).val) (e' : (q y).val + 1 = (q x).val)
    (hc : A.card = C.card) : p = q := by
  suffices A = C by subst C; exact frame_unique f g
  apply eq_of_subset_of_card_le _ hc.ge
  intro a ha
  by_contra h
  have hd := (g.part a).mpr h
  have hn : ¬ C ⊆ A := by
    intro sub
    have eq := eq_of_subset_of_card_le sub hc.le
    exact h (eq.symm ▸ ha)
  obtain ⟨b, hb, hb'⟩ := not_subset.mp hn
  have hB := (f.part b).mpr hb'
  have ay := lt_of_le_of_ne (g.gapMax e' hd) (f.excl ha f.right)
  have xb := lt_of_le_of_ne (g.gapMin e' hb) (f.excl f.left hB)
  have by' := lt_of_le_of_ne (f.gapMax e hB) (g.excl hb g.right)
  have xa := lt_of_le_of_ne (f.gapMin e ha) (g.excl g.left hd)
  exact (middle f e ha hB ay xb).asymm (middle g e' hb hd by' xa)

end OddBox12
