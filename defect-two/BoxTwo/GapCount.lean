import BoxTwo.Profile
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat

/-! Counting small order ideals of cells in the disjoint gap rectangles. -/
namespace BoxTwo.ProfileCount
open Finset
variable {s : ℕ → ℕ} {g : Finset Cell} {k : ℕ}

/-- Sites on which the offset (a,b) is legal. -/
def sites (s : ℕ → ℕ) (a b : ℕ) : Finset (ℕ × Bool) :=
  ((range 3).filter fun i => a < s i ∧ b < s (i+1)) ×ˢ univ

def origin (p : ℕ × Bool) : Cell := (p.1,p.2,0,0)
def domino (a b : ℕ) (p : ℕ × Bool) : Finset Cell :=
  {origin p, (p.1,p.2,a,b)}

def base (s : ℕ → ℕ) := (sites s 0 0).image origin
def arms (s : ℕ → ℕ) (a b : ℕ) := (sites s a b).image (domino a b)

def ideals (s : ℕ → ℕ) (k : ℕ) : Finset (Finset Cell) :=
  if k = 2 then
    (base s).powersetCard 2 ∪ (arms s 1 0 ∪ arms s 0 1)
  else (base s).powersetCard k

structure Valid (s : ℕ → ℕ) (g : Finset Cell) (k : ℕ) : Prop where
  card : g.card = k
  fits : ∀ i c a b, (i,c,a,b) ∈ g → a < s i ∧ b < s (i+1)
  down : ∀ i c a b, (i,c,a,b) ∈ g → ∀ x y, x ≤ a → y ≤ b → (i,c,x,y) ∈ g

@[simp] theorem mem_sites {a b i : ℕ} {c : Bool} :
    (i,c) ∈ sites s a b ↔ i < 3 ∧ a < s i ∧ b < s (i+1) := by
  simp [sites]

@[simp] theorem mem_base {a b i : ℕ} {c : Bool} :
    (i,c,a,b) ∈ base s ↔ i < 3 ∧ 0 < s i ∧ 0 < s (i+1) ∧ a = 0 ∧ b = 0 := by
  simp [base, origin, Prod.exists, eq_comm, and_assoc]

theorem valid_base (sub : g ⊆ base s) (hg : g.card = k) : Valid s g k := by
  refine ⟨hg, ?_, ?_⟩
  · intro i c a b h
    obtain ⟨_, h₁,h₂,rfl,rfl⟩ := mem_base.mp (sub h)
    exact ⟨h₁,h₂⟩
  · intro i c a b h x y hx hy
    obtain ⟨_, _, _,rfl,rfl⟩ := mem_base.mp (sub h)
    simpa [show x = 0 by omega, show y = 0 by omega] using h

theorem valid_domino {a b i : ℕ} {c : Bool} (h : a+b = 1)
    (hp : (i,c) ∈ sites s a b) : Valid s (domino a b (i,c)) 2 := by
  obtain ⟨_,h₁,h₂⟩ := mem_sites.mp hp
  refine ⟨?_, ?_, ?_⟩
  · have ne : (i,c,0,0) ≠ ((i,c,a,b) : Cell) := by simp; omega
    exact card_pair ne
  · intro j d x y hx
    simp [domino, origin] at hx
    rcases hx with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> omega
  · intro j d x y hx u v hu hv
    simp [domino, origin] at hx ⊢
    rcases hx with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> simp <;> omega

theorem valid_arm {a b : ℕ} (h : a+b = 1) (hg : g ∈ arms s a b) : Valid s g 2 := by
  obtain ⟨⟨i,c⟩,hp,rfl⟩ := mem_image.mp hg
  exact valid_domino h hp

theorem valid_of_mem_ideals (h : g ∈ ideals s k) : Valid s g k := by
  unfold ideals at h
  split_ifs at h with hk
  · subst k
    rw [mem_union, mem_powersetCard, mem_union] at h
    rcases h with ⟨sub,hg⟩ | h | h
    · exact valid_base sub hg
    · exact valid_arm (by decide) h
    · exact valid_arm (by decide) h
  · exact valid_base (mem_powersetCard.mp h).1 (mem_powersetCard.mp h).2

theorem has_arm (h : Valid s g k) (hk : k ≤ 2)
    (hs : ∀ i, 4 ≤ i → s i = 0)
    {a b i : ℕ} {c : Bool} (hn : a+b = 1) (he : (i,c,a,b) ∈ g) :
    k = 2 ∧ g ∈ arms s a b := by
  obtain ⟨h₁,h₂⟩ := h.fits _ _ _ _ he
  have hi : i < 3 := by
    by_contra! hn'
    rw [hs (i+1) (by omega)] at h₂
    omega
  have ne : (i,c,0,0) ≠ ((i,c,a,b) : Cell) := by simp; omega
  have sub : domino a b (i,c) ⊆ g := by
    refine insert_subset (h.down _ _ _ _ he 0 0 (by omega) (by omega)) ?_
    exact singleton_subset_iff.mpr he
  have hcard : (domino a b (i,c)).card = 2 := card_pair ne
  have eq := eq_of_subset_of_card_le sub (by rw [h.card,hcard]; exact hk)
  refine ⟨?_, mem_image.mpr ⟨(i,c), mem_sites.mpr ⟨hi,h₁,h₂⟩,eq⟩⟩
  rw [← h.card, ← eq, hcard]

theorem mem_ideals (hs : ∀ i, 4 ≤ i → s i = 0) (hk : k ≤ 2) :
    g ∈ ideals s k ↔ Valid s g k := by
  refine ⟨valid_of_mem_ideals, fun h => ?_⟩
  by_cases hsub : g ⊆ base s
  · have hp := mem_powersetCard.mpr (And.intro hsub h.card)
    unfold ideals
    split_ifs with h₂
    · subst k
      exact mem_union_left _ hp
    · exact hp
  · obtain ⟨⟨i,c,a,b⟩,he,hnot⟩ := not_subset.mp hsub
    obtain ⟨h₁,h₂⟩ := h.fits _ _ _ _ he
    have hi : i < 3 := by
      by_contra! hn
      rw [hs (i+1) (by omega)] at h₂
      omega
    rw [mem_base] at hnot
    rcases show 1 ≤ a ∨ 1 ≤ b by omega with ha | hb
    · obtain ⟨rfl,harm⟩ := has_arm h hk hs (by decide : 1 + 0 = (1:ℕ))
        (h.down _ _ _ _ he 1 0 ha (by omega))
      exact mem_union_right _ (mem_union_left _ harm)
    · obtain ⟨rfl,harm⟩ := has_arm h hk hs (by decide : 0 + 1 = (1:ℕ))
        (h.down _ _ _ _ he 0 1 (by omega) hb)
      exact mem_union_right _ (mem_union_right _ harm)
theorem origin_inj : Function.Injective origin := by
  rintro ⟨i,c⟩ ⟨j,d⟩ h
  simpa [origin] using h

theorem domino_inj (a b : ℕ) : Function.Injective (domino a b) := by
  rintro ⟨i,c⟩ ⟨j,d⟩ h
  have hmem : origin (i,c) ∈ domino a b (j,d) := h ▸ mem_insert_self _ _
  simp [domino,origin] at hmem
  simp
  tauto

theorem arms_disjoint : Disjoint (arms s 1 0) (arms s 0 1) := by
  rw [disjoint_left]
  intro g h h'
  obtain ⟨⟨i,c⟩,_,rfl⟩ := mem_image.mp h
  obtain ⟨⟨j,d⟩,_,he⟩ := mem_image.mp h'
  have hmem : (i,c,1,0) ∈ domino 0 1 (j,d) := by
    rw [he]
    simp [domino]
  simp [domino, origin] at hmem

theorem not_base_arm {a b : ℕ} (h : a+b = 1) (hg : g ∈ arms s a b) :
    ¬ g ⊆ base s := by
  obtain ⟨⟨i,c⟩,_,rfl⟩ := mem_image.mp hg
  intro hsub
  have := mem_base.mp (hsub (show (i,c,a,b) ∈ domino a b (i,c) by simp [domino]))
  omega

theorem base_disjoint : Disjoint ((base s).powersetCard 2) (arms s 1 0 ∪ arms s 0 1) := by
  rw [disjoint_left]
  intro g h h'
  rcases mem_union.mp h' with ha | ha
  · exact not_base_arm (by decide) ha (mem_powersetCard.mp h).1
  · exact not_base_arm (by decide) ha (mem_powersetCard.mp h).1

theorem ideals_zero (s : ℕ → ℕ) : (ideals s 0).card = 1 := by
  simp [ideals]

theorem ideals_one (s : ℕ → ℕ) : (ideals s 1).card = (sites s 0 0).card := by
  simp [ideals, base, card_image_of_injective _ origin_inj]

theorem ideals_two (s : ℕ → ℕ) : (ideals s 2).card =
    (sites s 0 0).card.choose 2 + ((sites s 1 0).card + (sites s 0 1).card) := by
  rw [ideals, if_pos rfl, card_union_of_disjoint base_disjoint, card_union_of_disjoint arms_disjoint]
  simp [base, arms, card_image_of_injective _ origin_inj,card_image_of_injective _ (domino_inj _ _)]

theorem sites_card (s : ℕ → ℕ) (a b : ℕ) : (sites s a b).card =
    ((if a < s 0 ∧ b < s 1 then 1 else 0) +
     (if a < s 1 ∧ b < s 2 then 1 else 0) +
     (if a < s 2 ∧ b < s 3 then 1 else 0)) * 2 := by
  have h (t : Finset ℕ) : t.card = ∑ _ ∈ t, (1:ℕ) := by simp
  rw [sites, card_product, card_univ, Fintype.card_bool, h, sum_filter]
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]

end BoxTwo.ProfileCount
