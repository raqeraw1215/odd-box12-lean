import BoxTwo.Basic

/-!
# A dominating edge at defect two

The elementary counting identities through `no_triangle` are reused from the
user's companion project OddBox12, file OddBox12/Graph.lean. The argument
below those identities supplies the stronger cut estimate used here.
-/

namespace BoxTwo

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

/-- If the complement of a maximum neighbourhood contains an edge,
the two degrees on that edge enjoy a sharper joint bound. -/
theorem internal_pair (ord : ∀ i j, R i j → i < j)
    (tri : ∀ i j k, R i j → R j k → ¬ R i k)
    (A : Finset V) {i j : V} (hi : i ∈ Aᶜ) (hj : j ∈ Aᶜ) (hij : R i j) :
    (nb R i).card + (nb R j).card ≤ A.card + (arcs R Aᶜ Aᶜ).card + 1 := by
  have disj : Disjoint (nb R i) (nb R j) := by
    refine disjoint_left.mpr fun k hk hk' => ?_
    exact no_triangle R ord tri (Or.inl hij) ((mem_nb R).mp hk) ((mem_nb R).mp hk')
  let f : V × V → V := fun z => if z.1 = i ∨ z.1 = j then z.2 else z.1
  -- Every internal neighbour except i can be read off from an internal edge.
  have sub : nb R i ∪ nb R j ⊆ insert i (A ∪ (arcs R Aᶜ Aᶜ).image f) := by
    intro k hk
    by_cases hkA : k ∈ A
    · exact mem_insert_of_mem (mem_union_left _ hkA)
    have hk' := mem_compl.mpr hkA
    by_cases hki : k = i
    · exact mem_insert.mpr (.inl hki)
    refine mem_insert_of_mem (mem_union_right _ ?_)
    by_cases hkj : k = j
    · exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hij⟩,
        by simp [f,hkj]⟩
    rcases mem_union.mp hk with h|h <;> rcases (mem_nb R).mp h with e|e
    · exact mem_image.mpr ⟨(i,k),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hk'⟩,e⟩,by simp [f]⟩
    · exact mem_image.mpr ⟨(k,i),mem_filter.mpr ⟨mem_product.mpr ⟨hk',hi⟩,e⟩,
        by simp [f,hki,hkj]⟩
    · exact mem_image.mpr ⟨(j,k),mem_filter.mpr ⟨mem_product.mpr ⟨hj,hk'⟩,e⟩,by simp [f]⟩
    · exact mem_image.mpr ⟨(k,j),mem_filter.mpr ⟨mem_product.mpr ⟨hk',hj⟩,e⟩,
        by simp [f,hki,hkj]⟩
  rw [← card_union_of_disjoint disj]
  apply (card_le_card sub).trans
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _)) _

/-- The odd-order case of the non-bipartite triangle-free edge bound.
Here it suffices to know that the indicated cut fails. -/
theorem bad_cut_bound {r : ℕ} (hn : Fintype.card V = 2*r+1)
    (ord : ∀ i j, R i j → i < j) (tri : ∀ i j k, R i j → R j k → ¬ R i k)
    (A : Finset V) (ind : (arcs R A A).card = 0)
    (hmax : ∀ i, (nb R i).card ≤ A.card) (hbad : (arcs R Aᶜ Aᶜ).card ≠ 0) :
    (arcs R univ univ).card ≤ r*r+1 := by
  obtain ⟨⟨i,j⟩, hm⟩ := card_pos.mp (Nat.pos_of_ne_zero hbad)
  obtain ⟨⟨hi,hj⟩, hij⟩ : (i ∈ Aᶜ ∧ j ∈ Aᶜ) ∧ R i j := by
    simpa only [arcs, mem_filter, mem_product] using hm
  have hi' : i ∈ Aᶜ.erase j := mem_erase.mpr ⟨ne_of_lt (ord i j hij),hi⟩
  have hp := internal_pair R ord tri A hi hj hij
  have he := count_all R ord A
  have hs := degree_sum R ord A
  have ht := card_add_card_compl A
  rw [hn] at ht
  let S := (Aᶜ.erase j).erase i
  have other : (∑ k ∈ S, (nb R k).card) ≤ S.card * A.card := by
    apply (sum_le_sum (s := S) (fun k _ => hmax k)).trans
    rw [sum_const, nsmul_eq_mul, Nat.cast_id]
  have size : S.card + A.card + 1 = 2*r := by
    have hpos := card_pos.mpr ⟨i,hi'⟩
    rw [card_erase_of_mem hj] at hpos
    rw [show S = (Aᶜ.erase j).erase i from rfl, card_erase_of_mem hi', card_erase_of_mem hj]
    omega
  have hprod : S.card * A.card + A.card ≤ r*r := by
    nlinarith [sq_nonneg ((A.card : ℤ) - r)]
  have hj' := sum_erase_add _ (fun k => (nb R k).card) hj
  have hi'' := sum_erase_add _ (fun k => (nb R k).card) hi'
  change (∑ k ∈ S, (nb R k).card) + (nb R i).card = (∑ k ∈ Aᶜ.erase j, (nb R k).card) at hi''
  change (∑ k ∈ Aᶜ.erase j, (nb R k).card) + (nb R j).card = (∑ k ∈ Aᶜ, (nb R k).card) at hj'
  omega

theorem dominating_edge {r : ℕ} (hr : 4 ≤ r) (hn : Fintype.card V = 2*r+1)
    (ord : ∀ i j, R i j → i < j) (tri : ∀ i j k, R i j → R j k → ¬ R i k)
    (cnt : (arcs R univ univ).card = r*(r+1)-2) :
    ∃ u v, R u v ∧ ∀ i, R i u ∨ R i v ∨ R u i ∨ R v i := by
  have lb : r*r+1 < (arcs R univ univ).card := by
    rw [cnt, Nat.mul_add, Nat.mul_one]
    omega
  have pos : 0 < (univ : Finset V).card := by rw [card_univ, hn]; omega
  obtain ⟨v, _, hmax⟩ := exists_max_image univ (fun i => (nb R i).card) (card_pos.mp pos)
  let A := nb R v
  have ind : (arcs R A A).card = 0 := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    rintro ⟨i,j⟩ h
    obtain ⟨⟨hi,hj⟩,hij⟩ : (i ∈ A ∧ j ∈ A) ∧ R i j := by
      simpa only [arcs, mem_filter, mem_product] using h
    exact no_triangle R ord tri ((mem_nb R).mp hi) ((mem_nb R).mp hj) (Or.inl hij)
  have ind' : (arcs R Aᶜ Aᶜ).card = 0 := by
    by_contra h
    exact (not_le_of_gt lb) (bad_cut_bound R hn ord tri A ind
      (fun i => hmax i (mem_univ i)) h)
  -- Some neighbour of v sees the whole complement. Otherwise each row
  -- misses at least one vertex and there are at most r² edges.
  have full : ∃ u ∈ A, ∀ i ∈ Aᶜ, i ∈ nb R u := by
    by_contra! miss
    have hu : v ∈ Aᶜ := mem_compl.mpr fun h =>
      ((mem_nb R).mp h).elim (fun t => lt_irrefl _ (ord _ _ t)) (fun t => lt_irrefl _ (ord _ _ t))
    have hv := card_pos.mpr ⟨v,hu⟩
    have hle : ∀ i ∈ A, (nb R i).card ≤ Aᶜ.card - 1 := by
      intro i hi
      obtain ⟨k,hk,hki⟩ := miss i hi
      have sub : nb R i ⊆ Aᶜ.erase k := by
        intro j hj
        refine mem_erase.mpr ⟨fun e => hki (e ▸ hj),mem_compl.mpr ?_⟩
        intro hj'
        exact no_triangle R ord tri ((mem_nb R).mp hi) ((mem_nb R).mp hj') ((mem_nb R).mp hj)
      simpa only [card_erase_of_mem hk] using card_le_card sub
    have ub := sum_le_sum hle
    rw [sum_const, nsmul_eq_mul, Nat.cast_id] at ub
    have he := count_all R ord Aᶜ
    have hs := degree_sum R ord Aᶜ
    rw [compl_compl] at he hs
    have ht := card_add_card_compl A
    rw [hn] at ht
    have size : A.card + (Aᶜ.card - 1) = 2*r := by omega
    have hprod : A.card * (Aᶜ.card - 1) ≤ r*r := by
      nlinarith [sq_nonneg ((A.card : ℤ) - r)]
    omega
  obtain ⟨u,hu,hfull⟩ := full
  have cover : ∀ i, (R v i ∨ R i v) ∨ (R u i ∨ R i u) := by
    intro i
    by_cases hi : i ∈ A
    · exact Or.inl ((mem_nb R).mp hi)
    · exact Or.inr ((mem_nb R).mp (hfull i (mem_compl.mpr hi)))
  rcases (mem_nb R).mp hu with h | h
  · refine ⟨v,u,h,fun i => ?_⟩
    specialize cover i
    tauto
  · refine ⟨u,v,h,fun i => ?_⟩
    specialize cover i
    tauto

end GraphProof

theorem anchor_of_count {r : ℕ} (hr : 4 ≤ r) {p : Equiv.Perm (Fin (2*r+1))}
    (cnt : b p = r*(r+1)-2) : Anchor p := by
  apply GraphProof.dominating_edge (Cov p) hr (Fintype.card_fin _)
  · exact fun _ _ h => h.1
  · exact fun _ j _ hij hjk hik => hik.2.2 j hij.1 hjk.1 hij.2.1 hjk.2.1
  · rwa [GraphProof.arcs, univ_product_univ]

end BoxTwo
