import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangle-free graphs one edge below the odd Mantel bound

Use an orientation `R` following the vertex order. A maximum-degree vertex
gives a canonical cut into its neighbourhood and the rest. The sum of
degrees on the second side has room for at most one internal edge. Such an
edge would have two disjoint neighbourhoods of maximum size, both inside
the first side together with the two endpoints.
-/

namespace OddBox12

open Finset

namespace GraphProof

variable {V : Type*} [LinearOrder V] [Fintype V]
variable (R : V → V → Prop) [DecidableRel R]

/-- Oriented edges from a set to a set. -/
def arcs (S T : Finset V) : Finset (V × V) :=
  (S ×ˢ T).filter (fun p => R p.1 p.2)

/-- Pairs in the rectangle that are adjacent in either direction. -/
def links (S T : Finset V) : Finset (V × V) :=
  (S ×ˢ T).filter (fun p => R p.1 p.2 ∨ R p.2 p.1)

def nb (i : V) : Finset V :=
  univ.filter (fun j => R i j ∨ R j i)

omit [LinearOrder V] in
theorem mem_nb {i j : V} : j ∈ nb R i ↔ R i j ∨ R j i := by
  simp [nb]

omit [LinearOrder V] [Fintype V] in
theorem count_arcs (S T : Finset V) :
    (arcs R S T).card = ∑ i ∈ S, ∑ j ∈ T, if R i j then 1 else 0 := by
  rw [arcs, card_filter, sum_product]

omit [Fintype V] in
theorem count_links (ord : ∀ i j, R i j → i < j) (S T : Finset V) :
    (links R S T).card = (arcs R S T).card + (arcs R T S).card := by
  rw [links, card_filter, sum_product, count_arcs, count_arcs,
    sum_comm (s := T) (t := S), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · have h' : ¬ R j i := fun e => lt_asymm (ord _ _ h) (ord _ _ e)
    simp [h, h']
  · simp [h]

theorem count_rows (S T : Finset V) :
    (arcs R univ T).card = (arcs R S T).card + (arcs R Sᶜ T).card := by
  simp only [count_arcs]
  exact (sum_add_sum_compl S _).symm

theorem count_cols (S T : Finset V) :
    (arcs R T univ).card = (arcs R T S).card + (arcs R T Sᶜ).card := by
  simp only [count_arcs]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (sum_add_sum_compl S _).symm

theorem count_all (ord : ∀ i j, R i j → i < j) (A : Finset V) :
    (arcs R univ univ).card =
      (arcs R A A).card + (links R A Aᶜ).card + (arcs R Aᶜ Aᶜ).card := by
  rw [count_rows R A, count_cols R A A, count_cols R A Aᶜ, count_links R ord]
  omega

theorem degree_sum (ord : ∀ i j, R i j → i < j) (A : Finset V) :
    (∑ i ∈ Aᶜ, (nb R i).card) =
      (links R A Aᶜ).card + 2 * (arcs R Aᶜ Aᶜ).card := by
  have h : (∑ i ∈ Aᶜ, (nb R i).card) = (links R Aᶜ univ).card := by
    simp only [nb, links, card_filter, sum_product]
  rw [h, count_links R ord, count_cols R A Aᶜ, count_rows R A Aᶜ, count_links R ord]
  omega

omit [Fintype V] [DecidableRel R] in
theorem no_triangle (ord : ∀ i j, R i j → i < j)
    (tri : ∀ i j k, R i j → R j k → ¬ R i k)
    {i j k : V} (h : R i j ∨ R j i) (a : R i k ∨ R k i) (b : R j k ∨ R k j) : False := by
  rcases h with h|h <;> rcases a with a|a <;> rcases b with b|b
  · exact tri _ _ _ h b a
  · exact tri _ _ _ a b h
  · exact lt_asymm (ord _ _ a) (lt_trans (ord _ _ h) (ord _ _ b))
  · exact tri _ _ _ a h b
  · exact tri _ _ _ h a b
  · exact lt_asymm (ord _ _ a) (lt_trans (ord _ _ b) (ord _ _ h))
  · exact tri _ _ _ b a h
  · exact tri _ _ _ b h a

theorem balanced {r d s : ℕ} (hs : d + s = 2*r + 1)
    (hb : r*(r+1) - 1 ≤ s*d) :
    (d = r ∧ s = r+1) ∨ (d = r+1 ∧ s = r) := by
  have he : r*(r+1) ≤ s*d + 1 := by omega
  have h1 : r ≤ d := by
    by_contra! hd
    zify at he hs hd
    nlinarith [sq_nonneg ((d : ℤ) - r + 1)]
  have h2 : d ≤ r+1 := by
    by_contra! hd
    zify at he hs hd
    nlinarith [sq_nonneg ((d : ℤ) - r - 2)]
  omega

/-- With all degrees on the second side saturated, there cannot be
exactly one internal edge there. -/
theorem exclude_one (ord : ∀ i j, R i j → i < j)
    (tri : ∀ i j k, R i j → R j k → ¬ R i k)
    (A : Finset V) (hd : 3 ≤ A.card)
    (hdeg : ∀ i ∈ Aᶜ, (nb R i).card = A.card)
    (hcount : (arcs R Aᶜ Aᶜ).card = 1) : False := by
  obtain ⟨⟨i,j⟩, he⟩ := card_eq_one.mp hcount
  have hm : (i,j) ∈ arcs R Aᶜ Aᶜ := he.symm ▸ mem_singleton_self _
  obtain ⟨⟨hi,hj⟩, hij⟩ : (i ∈ Aᶜ ∧ j ∈ Aᶜ) ∧ R i j := by
    simpa only [arcs, mem_filter, mem_product] using hm
  have uniq : ∀ a b, a ∈ Aᶜ → b ∈ Aᶜ → R a b → a = i ∧ b = j := by
    intro a b ha hb hab
    have h : (a,b) ∈ arcs R Aᶜ Aᶜ := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩
    simpa only [he, mem_singleton, Prod.mk.injEq] using h
  have sub : ∀ a ∈ Aᶜ, nb R a ⊆ insert i (insert j A) := by
    intro a ha b hb
    by_cases h : b ∈ A
    · simp [h]
    rcases (mem_nb R).mp hb with h'|h'
    · simp [(uniq a b ha (mem_compl.mpr h) h').2]
    · simp [(uniq b a (mem_compl.mpr h) ha h').1]
  have disj : Disjoint (nb R i) (nb R j) := by
    refine disjoint_left.mpr fun k hk hk' => ?_
    exact no_triangle R ord tri (Or.inl hij) ((mem_nb R).mp hk) ((mem_nb R).mp hk')
  have bound := card_le_card (union_subset (sub i hi) (sub j hj))
  rw [card_union_of_disjoint disj, hdeg i hi, hdeg j hj] at bound
  have hi' := card_insert_le i (insert j A)
  have hj' := card_insert_le j A
  omega

theorem cut {r : ℕ} (hr : 3 ≤ r) (hn : Fintype.card V = 2*r+1)
    (ord : ∀ i j, R i j → i < j) (tri : ∀ i j k, R i j → R j k → ¬ R i k)
    (cnt : (arcs R univ univ).card = r*(r+1)-1) :
    ∃ A : Finset V, A.card = r ∧ Aᶜ.card = r+1 ∧
      (arcs R A A).card = 0 ∧ (arcs R Aᶜ Aᶜ).card = 0 := by
  have pos : 0 < (univ : Finset V).card := by rw [card_univ, hn]; omega
  obtain ⟨v, _, hmax⟩ := exists_max_image univ (fun i => (nb R i).card) (card_pos.mp pos)
  let A := nb R v
  have ind : (arcs R A A).card = 0 := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    rintro ⟨i,j⟩ h
    obtain ⟨⟨hi,hj⟩,hij⟩ : (i ∈ A ∧ j ∈ A) ∧ R i j := by
      simpa only [arcs, mem_filter, mem_product] using h
    exact no_triangle R ord tri ((mem_nb R).mp hi) ((mem_nb R).mp hj) (Or.inl hij)
  have hle : ∀ i ∈ Aᶜ, (nb R i).card ≤ A.card := fun i _ => hmax i (mem_univ i)
  have he := count_all R ord A
  have hs := degree_sum R ord A
  have ub := sum_le_sum hle
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at ub
  have ht := card_add_card_compl A
  rw [hn] at ht
  have bal := balanced ht (by omega)
  have hprod : Aᶜ.card * A.card = r*(r+1) := by
    rcases bal with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h']
    exact Nat.mul_comm _ _
  have ind' : (arcs R Aᶜ Aᶜ).card = 0 := by
    by_contra hp
    have sat : ∀ i ∈ Aᶜ, (nb R i).card = A.card := by
      apply (sum_eq_sum_iff_of_le hle).mp
      rw [sum_const, nsmul_eq_mul, Nat.cast_id]
      omega
    exact exclude_one R ord tri A (by omega) sat (by omega)
  rcases bal with ⟨h,h'⟩|⟨h,h'⟩
  · exact ⟨A,h,h',ind,ind'⟩
  · exact ⟨Aᶜ,h',by rw [compl_compl,h],ind',by rw [compl_compl,ind]⟩

omit [LinearOrder V] [Fintype V] in
theorem independent_iff (A : Finset V) :
    (arcs R A A).card = 0 ↔ ∀ i ∈ A, ∀ j ∈ A, ¬ (R i j ∨ R j i) := by
  constructor
  · intro h i hi j hj e
    have nope : ∀ a ∈ A, ∀ b ∈ A, ¬ R a b := by
      intro a ha b hb h'
      have hm : (a,b) ∈ arcs R A A := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,h'⟩
      rw [card_eq_zero.mp h] at hm
      exact notMem_empty _ hm
    exact e.elim (nope i hi j hj) (nope j hj i hi)
  · intro h
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    rintro ⟨i,j⟩ e
    obtain ⟨⟨hi,hj⟩,hij⟩ : (i ∈ A ∧ j ∈ A) ∧ R i j := by
      simpa only [arcs, mem_filter, mem_product] using e
    exact h i hi j hj (Or.inl hij)

omit [Fintype V] in
theorem one_gap (A B : Finset V) (h : (links R A B).card + 1 = A.card * B.card) :
    ∃ x ∈ A, ∃ y ∈ B, ∀ i ∈ A, ∀ j ∈ B, (R i j ∨ R j i) ↔ (i ≠ x ∨ j ≠ y) := by
  have hc : ((A ×ˢ B) \ links R A B).card = 1 := by
    rw [card_sdiff_of_subset (show links R A B ⊆ A ×ˢ B from filter_subset _ _), card_product]
    omega
  obtain ⟨⟨x,y⟩,he⟩ := card_eq_one.mp hc
  have hm : (x,y) ∈ (A ×ˢ B) \ links R A B := he.symm ▸ mem_singleton_self _
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_sdiff.mp hm).1
  refine ⟨x,hx,y,hy,?_⟩
  intro i hi j hj
  constructor
  · intro e
    by_cases hix : i = x
    · subst i
      refine Or.inr fun hjy => ?_
      subst j
      exact (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,e⟩)
    · exact Or.inl hix
  · intro hne
    by_contra e
    have h' : (i,j) ∈ (A ×ˢ B) \ links R A B :=
      mem_sdiff.mpr ⟨mem_product.mpr ⟨hi,hj⟩, fun m => e (mem_filter.mp m).2⟩
    rw [he, mem_singleton, Prod.mk.injEq] at h'
    exact hne.elim (fun t => t h'.1) (fun t => t h'.2)

end GraphProof

open GraphProof

variable {r : ℕ}

/-- A complete bipartite graph less one edge, recording the smaller side first. -/
abbrev NearGraph (R : Fin (2*r+1) → Fin (2*r+1) → Prop)
    (A B : Finset (Fin (2*r+1))) (x y : Fin (2*r+1)) : Prop :=
  A.card = r ∧ B.card = r+1 ∧ (∀ i, i ∈ B ↔ i ∉ A) ∧ x ∈ A ∧ y ∈ B ∧
    (∀ i j, (R i j ∨ R j i) ↔
      ((i ∈ A ∧ j ∈ B ∧ (i ≠ x ∨ j ≠ y)) ∨ (j ∈ A ∧ i ∈ B ∧ (j ≠ x ∨ i ≠ y))))

theorem near_graph (hr : 3 ≤ r) (R : Fin (2*r+1) → Fin (2*r+1) → Prop)
    [DecidableRel R] (ord : ∀ i j, R i j → i < j)
    (tri : ∀ i j k, R i j → R j k → ¬ R i k)
    (cnt : (univ.filter (fun p : Fin (2*r+1) × Fin (2*r+1) => R p.1 p.2)).card
      = r*(r+1)-1) : ∃ A B x y, NearGraph R A B x y := by
  have total : (arcs R univ univ).card = r*(r+1)-1 := by
    rwa [arcs, univ_product_univ]
  obtain ⟨A,hA,hB,hAA,hBB⟩ := cut R hr (Fintype.card_fin _) ord tri total
  have hgap : (links R A Aᶜ).card + 1 = A.card * Aᶜ.card := by
    rw [count_all R ord A, hAA, hBB, zero_add, add_zero] at total
    rw [hA, hB, total, Nat.sub_add_cancel]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨x,hx,y,hy,e⟩ := one_gap R A Aᶜ hgap
  refine ⟨A,Aᶜ,x,y,hA,hB,fun _ => mem_compl,hx,hy,?_⟩
  intro i j
  constructor
  · intro h
    by_cases hi : i ∈ A
    · have hj : j ∈ Aᶜ := mem_compl.mpr fun t => (independent_iff R A).mp hAA i hi j t h
      exact Or.inl ⟨hi,hj,(e i hi j hj).mp h⟩
    · have hi' := mem_compl.mpr hi
      have hj : j ∈ A := by
        by_contra t
        exact (independent_iff R Aᶜ).mp hBB i hi' j (mem_compl.mpr t) h
      exact Or.inr ⟨hj,hi',(e j hj i hi').mp h.symm⟩
  · rintro (⟨hi,hj,hne⟩|⟨hj,hi,hne⟩)
    · exact (e i hi j hj).mpr hne
    · exact ((e j hj i hi).mpr hne).symm

variable {A B A' B' : Finset (Fin (2*r+1))} {x y x' y' : Fin (2*r+1)}

theorem count_of_near_graph (R : Fin (2*r+1) → Fin (2*r+1) → Prop) [DecidableRel R]
    (ord : ∀ i j, R i j → i < j) (h : NearGraph R A B x y) :
    (univ.filter (fun p : Fin (2*r+1) × Fin (2*r+1) => R p.1 p.2)).card
      = r*(r+1)-1 := by
  obtain ⟨hA,hB,hc,hx,hy,e⟩ := h
  have eqB : B = Aᶜ := by ext i; rw [hc, mem_compl]
  subst B
  have hAA : (arcs R A A).card = 0 := by
    rw [independent_iff]
    intro i hi j hj
    simp [e, hi, hj]
  have hBB : (arcs R Aᶜ Aᶜ).card = 0 := by
    rw [independent_iff]
    intro i hi j hj
    simp [e, mem_compl.mp hi, mem_compl.mp hj]
  have he : links R A Aᶜ = (A ×ˢ Aᶜ).erase (x,y) := by
    ext ⟨i,j⟩
    simp only [links, mem_filter, mem_product, mem_erase, Ne, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hi,hj⟩,h⟩
      refine ⟨?_,hi,hj⟩
      rintro ⟨rfl,rfl⟩
      simp [e, hi, mem_compl.mp hj] at h
    · rintro ⟨hne,hi,hj⟩
      refine ⟨⟨hi,hj⟩,(e _ _).mpr (Or.inl ⟨hi,hj,?_⟩)⟩
      exact or_iff_not_imp_left.mpr fun h1 h2 => hne ⟨not_not.mp h1,h2⟩
  have hm : (x,y) ∈ A ×ˢ Aᶜ := mem_product.mpr ⟨hx,hy⟩
  have total := count_all R ord A
  rw [hAA, hBB, zero_add, add_zero, he, card_erase_of_mem hm, card_product,
    hA, hB, arcs, univ_product_univ] at total
  exact total

/-- The larger side is the neighbourhood of any ordinary vertex on the
smaller side. In particular the ordered cut and the missing pair are unique. -/
theorem near_graph_unique (hr : 3 ≤ r) {R : Fin (2*r+1) → Fin (2*r+1) → Prop}
    (h : NearGraph R A B x y) (h' : NearGraph R A' B' x' y') :
    A = A' ∧ B = B' ∧ x = x' ∧ y = y' := by
  obtain ⟨hA,hB,hc,hx,hy,e⟩ := h
  obtain ⟨hA',hB',hc',_,_,e'⟩ := h'
  have pos : 0 < (A.erase x).card := by rw [card_erase_of_mem hx,hA]; omega
  obtain ⟨a,ha⟩ := card_pos.mp pos
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  have adj : ∀ b ∈ B, R a b ∨ R b a :=
    fun b hb => (e a b).mpr (Or.inl ⟨ha,hb,Or.inl hne⟩)
  have ha' : a ∈ A' := by
    by_contra hn
    have sub : B ⊆ A' := by
      intro b hb
      rcases (e' a b).mp (adj b hb) with f|f
      · exact False.elim (hn f.1)
      · exact f.1
    have := card_le_card sub
    omega
  have sub : B ⊆ B' := by
    intro b hb
    rcases (e' a b).mp (adj b hb) with f|f
    · exact f.2.1
    · exact False.elim ((hc' a).mp f.2.1 ha')
  have eqB := eq_of_subset_of_card_le sub (by omega)
  have eqA : A = A' := by
    ext i
    have hiff : i ∉ A ↔ i ∉ A' := by rw [← hc, ← hc', eqB]
    exact not_iff_not.mp hiff
  have gap : ¬ (R x y ∨ R y x) := by simp [e, (hc y).mp hy]
  have hn : ¬ (x ≠ x' ∨ y ≠ y') :=
    fun hne' => gap ((e' x y).mpr (Or.inl ⟨eqA ▸ hx,eqB ▸ hy,hne'⟩))
  exact ⟨eqA,eqB,not_not.mp (fun h => hn (Or.inl h)),not_not.mp (fun h => hn (Or.inr h))⟩

end OddBox12

