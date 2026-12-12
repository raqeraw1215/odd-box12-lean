import BoxTwo.Board
import Mathlib.Data.Finset.Sort
import Mathlib.Order.RelClasses

/-!
# Realizing a profile

After selecting one coordinate, each level is an ordered antichain. At each
boundary, reverse just the comparisons recorded by the corresponding order
ideal. A point untouched by any gap in an interior level rules out backward
jumps through two boundaries and also provides the required cover witnesses.
-/

namespace BoxTwo
open Finset
variable {r : ℕ} {P : Profile} {c : Bool} {x y z : Pt P.s}

namespace Place

/-- The rank, measured from the left, touched by a cell at a given level. -/
private def touched (s : ℕ → ℕ) (i : ℕ) (w : Cell) : ℕ :=
  if w.1 = i then (if w.2.1 then w.2.2.1 else s i - 1 - w.2.2.1)
  else if w.2.1 then s i - 1 - w.2.2.2 else w.2.2.2

/-- Interior levels have points untouched by any gap. -/
theorem clear {i : ℕ} (h : P.gaps.card < P.s i) :
    ∃ y : Pt P.s, y.l = i ∧
      (∀ (x : Pt P.s) c, x.l + 1 = y.l → cell c x y ∉ P.gaps) ∧
      (∀ (z : Pt P.s) c, y.l + 1 = z.l → cell c y z ∉ P.gaps) := by
  have hc : (P.gaps.image (touched P.s i)).card < (range (P.s i)).card := by
    rw [card_range]
    exact card_image_le.trans_lt h
  obtain ⟨k, hk, ha⟩ := exists_mem_notMem_of_card_lt_card hc
  replace hk := mem_range.mp hk
  let y : Pt P.s := ⟨i,k,hk⟩
  refine ⟨y, rfl, ?_, ?_⟩
  · intro x c hxy hg
    apply ha
    refine mem_image.mpr ⟨cell c x y, hg, ?_⟩
    have hne : x.l ≠ i := (show x.l < i from hxy.le).ne
    cases c <;> simp [touched, cell, idx, y, hne]
    omega
  · intro z c _ hg
    apply ha
    refine mem_image.mpr ⟨cell c y z, hg, ?_⟩
    cases c <;> simp [touched, cell, idx, y] <;> omega

theorem inner (G : Good r P) (B : Bounds P) {i : ℕ}
    (lo : 0 < i) (hi : i < z.l) : P.gaps.card < P.s i := by
  have hz := level_le G.stop z
  rcases (show i = 1 ∨ i = 2 ∧ z.l = 3 by omega) with e | ⟨e, f⟩
  · exact e.symm ▸ B.mid
  · have ht := z.lt
    rw [f] at ht
    rw [e]
    exact B.mid' (by omega)

private theorem left (G : Good r P) (g : cell c x y ∈ P.gaps)
    (e : x.l = z.l) (h : idx c x ≤ idx c z) : cell c z y ∈ P.gaps := by
  unfold cell at *
  rw [← e]
  exact G.down _ _ _ _ g _ _ (by omega) le_rfl

private theorem right (G : Good r P) (g : cell c x y ∈ P.gaps)
    (h : idx c z ≤ idx c y) : cell c x z ∈ P.gaps :=
  G.down _ _ _ _ g _ _ le_rfl h

private theorem no_double (G : Good r P) (B : Bounds P) (e : x.l + 1 = y.l)
    (f : y.l + 1 = z.l) (g : cell c x y ∈ P.gaps) (k : cell c y z ∈ P.gaps) :
    False := by
  obtain ⟨t, ht, a, b⟩ := clear (inner G B (z := z) (i := y.l) (by omega) (by omega))
  rcases le_total (idx c t) (idx c y) with u | u
  · exact a x c (by omega) (right G g u)
  · exact b z c (by omega) (left G k ht.symm u)

/-- Two coordinates cannot both reverse the same comparison. -/
theorem no_overlap (G : Good r P) (B : Bounds P) (e : x.l + 1 = y.l)
    (g : cell false x y ∈ P.gaps) (k : cell true x y ∈ P.gaps) : False := by
  by_cases hx : x.l = 0
  · obtain ⟨t, ht, a, _⟩ := clear B.mid
    have et : y.l = t.l := by omega
    rcases le_total t.k y.k with u | u
    · exact a x false (by omega) (right G g u)
    · apply a x true (by omega)
      apply right G k
      simp only [idx, if_true, et]
      omega
  · obtain ⟨t, ht, _, b⟩ := clear (inner G B (z := y) (i := x.l) (by omega) (by omega))
    rcases le_total x.k t.k with u | u
    · exact b y false (by omega) (left G g ht.symm u)
    · apply b y true (by omega)
      apply left G k ht.symm
      simp only [idx, if_true, ht]
      omega

private def rel (P : Profile) (c : Bool) (x y : Pt P.s) : Prop :=
  (x.l = y.l ∧ idx c x < idx c y) ∨
  (x.l < y.l ∧ (x.l + 1 = y.l → cell c x y ∉ P.gaps)) ∨
  (y.l + 1 = x.l ∧ cell c y x ∈ P.gaps)

private theorem trans (G : Good r P) (B : Bounds P) (a : rel P c x y)
    (b : rel P c y z) : rel P c x z := by
  rcases a with ⟨e, g⟩ | ⟨e, g⟩ | ⟨e, g⟩ <;>
    rcases b with ⟨f, k⟩ | ⟨f, k⟩ | ⟨f, k⟩
  · exact .inl ⟨e.trans f, g.trans k⟩
  · exact .inr (.inl ⟨by omega, fun _ t => k (by omega) (left G t e g.le)⟩)
  · exact .inr (.inr ⟨by omega, right G k g.le⟩)
  · exact .inr (.inl ⟨by omega, fun _ t => g (by omega) (right G t k.le)⟩)
  · exact .inr (.inl ⟨by omega, fun h => by omega⟩)
  · by_cases h : x.l = z.l
    · exact .inl ⟨h, lt_of_not_ge fun t => g (by omega) (left G k h.symm t)⟩
    · exact .inr (.inl ⟨by omega, fun q t => no_double G B q f t k⟩)
  · exact .inr (.inr ⟨by omega, left G g f k.le⟩)
  · by_cases h : x.l = z.l
    · exact .inl ⟨h, lt_of_not_ge fun t => k (by omega) (right G g t)⟩
    · exact .inr (.inl ⟨by omega, fun q t => no_double G B e q g t⟩)
  · exact (no_double G B f e k g).elim

private theorem trich (P : Profile) (c : Bool) (x y : Pt P.s) :
    rel P c x y ∨ x = y ∨ rel P c y x := by
  rcases lt_trichotomy x.l y.l with h | h | h
  · by_cases a : x.l + 1 = y.l ∧ cell c x y ∈ P.gaps
    · exact .inr (.inr (.inr (.inr a)))
    · exact .inl (.inr (.inl ⟨h, fun e t => a ⟨e,t⟩⟩))
  · rcases lt_trichotomy (idx c x) (idx c y) with e | e | e
    · exact .inl (.inl ⟨h,e⟩)
    · refine .inr (.inl (Pt.ext h ?_))
      have := x.lt
      have := y.lt
      cases c <;> simp [idx] at e <;> rw [h] at * <;> omega
    · exact .inr (.inr (.inl ⟨h.symm,e⟩))
  · by_cases a : y.l + 1 = x.l ∧ cell c y x ∈ P.gaps
    · exact .inl (.inr (.inr a))
    · exact .inr (.inr (.inr (.inl ⟨h, fun e t => a ⟨e,t⟩⟩)))

private theorem strict (G : Good r P) (B : Bounds P) (c : Bool) :
    IsStrictTotalOrder (Pt P.s) (rel P c) where
  irrefl x := by simp [rel]
  trans _ _ _ := trans G B
  trichotomous := trich P c

end Place
open Place

theorem realize (G : Good r P) (B : Bounds P) (c : Bool) :
    ∃ e : Pt P.s ≃ Fin (2*r+1), OrderSpec P c e := by
  classical
  obtain ⟨e⟩ := ptEquiv G.stop G.size
  letI := Fintype.ofEquiv _ e.symm
  letI := strict G B c
  letI := linearOrderOfSTO (rel P c)
  have card : Fintype.card (Pt P.s) = 2*r+1 := (Fintype.card_congr e).trans (Fintype.card_fin _)
  let f := (Fintype.orderIsoFinOfCardEq (Pt P.s) card).symm
  have ord (x y : Pt P.s) : f x < f y ↔ rel P c x y := f.lt_iff_lt
  refine ⟨f.toEquiv, ?_, ?_, ?_⟩
  · intro x y h
    rw [OrderIso.coe_toEquiv, ord]
    simp [rel, h]
  · intro x y h
    exact (ord x y).mpr (.inr (.inl ⟨by omega, fun q => by omega⟩))
  · intro x y h
    rw [OrderIso.coe_toEquiv, ord]
    simp [rel, ← h]

private theorem forward {n : ℕ} {e : Pt P.s ≃ Fin n}
    (h : OrderSpec P c e) (hl : x.l < y.l)
    (hg : x.l + 1 = y.l → cell c x y ∉ P.gaps) : e x < e y := by
  by_cases a : x.l + 1 = y.l
  · have ne : x ≠ y := fun g => hl.ne (congrArg Pt.l g)
    exact lt_of_le_of_ne (le_of_not_gt (fun t => hg a ((h.gap x y a).mp t))) (e.injective.ne ne)
  · exact h.far _ _ (by omega)

theorem rep_height {n : ℕ} {e : Pt P.s ≃ Fin n} {p : Equiv.Perm (Fin n)}
    (G : Good r P) (B : Bounds P) (hx : OrderSpec P false e)
    (hy : OrderSpec P true (e.trans p)) : Height p (fun i => (e.symm i).l) := by
  have inc (x y : Pt P.s) (h : e x < e y) (k : p (e x) < p (e y)) : x.l < y.l := by
    rcases lt_trichotomy x.l y.l with a | a | a
    · exact a
    · have b := (hx.same _ _ a).mp h
      have d := (hy.same _ _ a).mp k
      simp [idx, a] at b d
      omega
    · by_cases b : y.l + 1 = x.l
      · exact (no_overlap G B b ((hx.gap _ _ b).mp h) ((hy.gap _ _ b).mp k)).elim
      · exact (lt_asymm h (hx.far y x (by omega))).elim
  refine ⟨?_, fun i => level_le G.stop _, ?_, ?_, ?_⟩
  · let x : Pt P.s := ⟨0,0,G.pos.1⟩
    exact ⟨e x, by rw [e.symm_apply_apply]⟩
  · intro i j h k
    apply inc <;> simpa
  · intro i j a
    have b := hx.far _ _ a
    have d := hy.far _ _ a
    simpa using And.intro b d
  · intro i j h
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨z, rfl⟩ := e.surjective j
    simp only [e.symm_apply_apply]
    have a := inc _ _ h.1 h.2.1
    by_contra bad
    have b : x.l + 1 < z.l := by omega
    obtain ⟨y, f, g, k⟩ := clear (inner G B (by omega) b)
    exact h.2.2 (e y)
      (forward (x := x) (y := y) hx (by omega) (g x false))
      (forward (x := y) (y := z) hx (by omega) (k z false))
      (forward (x := x) (y := y) hy (by omega) (g x true))
      (forward (x := y) (y := z) hy (by omega) (k z true))

end BoxTwo
