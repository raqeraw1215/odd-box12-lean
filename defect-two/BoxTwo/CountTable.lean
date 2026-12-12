import BoxTwo.GapCount
import BoxTwo.Budget

/-!
An ordered pair of parity-class sizes (m,n) leaves two free layer sizes:
x is the first, z the last. Their product consumes part of the total
defect d. The residual defect is counted by GapCount.ideals.
-/
namespace BoxTwo.ProfileCount
open Finset
open scoped Classical
noncomputable section

variable {m n d x z : ℕ} {P : Profile}

def sizes (m n x z i : ℕ) :=
  if i = 0 then x else if i = 1 then n-z else if i = 2 then m-x else if i = 3 then z else 0

def chunk (m n d x z : ℕ) : Finset Profile :=
  if x*z ≤ d then (ideals (sizes m n x z) (d-x*z)).image (Profile.mk (sizes m n x z))
  else ∅

def row (m n d x : ℕ) : Finset Profile :=
  chunk m n d x 0 ∪ (chunk m n d x 1 ∪ chunk m n d x 2)

def table (m n d : ℕ) : Finset Profile :=
  (Icc 1 m).biUnion (row m n d)

theorem mem_chunk :
    P ∈ chunk m n d x z ↔ x*z ≤ d ∧ P.s = sizes m n x z ∧
      P.gaps ∈ ideals (sizes m n x z) (d-x*z) := by
  cases P
  by_cases h : x*z ≤ d <;> simp [chunk, h, eq_comm, and_comm]

theorem mem_row :
    P ∈ row m n d x ↔ ∃ z ≤ 2, P ∈ chunk m n d x z := by
  rw [row, mem_union, mem_union]
  constructor
  · rintro (h | h | h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
  · rintro ⟨z,hz,h⟩
    rcases show z = 0 ∨ z = 1 ∨ z = 2 by omega with rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem stop_sizes (m n x z i : ℕ) (hi : 4 ≤ i) : sizes m n x z i = 0 := by
  simp [sizes, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega]

theorem mem_table {P : Profile} {r m n d : ℕ} (hr : 4 ≤ r) (h : Shape r m n d) :
    P ∈ table m n d ↔ Good r P ∧ P.s 0 + P.s 2 = m ∧
      P.s 1 + P.s 3 = n ∧ P.s 0 * P.s 3 + P.gaps.card = d := by
  have hd : d ≤ 2 := by unfold Shape at h; omega
  have hn : 3 ≤ n := by unfold Shape at h; omega
  have hm : 3 ≤ m := by unfold Shape at h; omega
  rw [table, mem_biUnion]
  constructor
  · rintro ⟨x,hx,hrow⟩
    rw [mem_Icc] at hx
    obtain ⟨z,hz,hchunk⟩ := mem_row.mp hrow
    obtain ⟨hprod,heq,hg⟩ := mem_chunk.mp hchunk
    have hvalid : Valid P.s P.gaps (d-x*z) := by rw [heq]; exact valid_of_mem_ideals hg
    have h₀ : P.s 0 = x := by rw [heq]; rfl
    have h₁ : P.s 1 = n-z := by rw [heq]; rfl
    have h₂ : P.s 2 = m-x := by rw [heq]; rfl
    have h₃ : P.s 3 = z := by rw [heq]; rfl
    have h₄ : P.s 0 + P.s 2 = m := by omega
    have h₅ : P.s 1 + P.s 3 = n := by omega
    have h₆ : P.s 0 * P.s 3 + P.gaps.card = d := by
      rw [h₀,h₃,hvalid.card]; omega
    obtain ⟨hs,hsc⟩ := of_shape (P:=P) hr (by rw [h₄,h₅,h₆]; exact h)
    refine ⟨⟨hs,by omega,?_,?_,hvalid.fits,hvalid.down,hsc⟩,h₄,h₅,h₆⟩
    · intro hz'
      have : x ≤ x*z := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · rw [heq]
      exact stop_sizes _ _ _ _
  · rintro ⟨g,h₁,h₂,h₃⟩
    obtain ⟨hp,hq⟩ := g.pos
    have hprod : P.s 3 ≤ P.s 0 * P.s 3 := Nat.le_mul_of_pos_left _ hp
    refine ⟨P.s 0,mem_Icc.mpr (by omega), mem_row.mpr ⟨P.s 3, by omega, mem_chunk.mpr ?_⟩⟩
    have eq : P.s = sizes m n (P.s 0) (P.s 3) := by
      funext i
      rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega with
        rfl | rfl | rfl | rfl | hi
      · rfl
      · simp [sizes]; omega
      · simp [sizes]; omega
      · rfl
      · rw [stop_sizes _ _ _ _ _ hi, g.stop _ hi]
    refine ⟨by omega, eq, ?_⟩
    rw [← eq]
    exact (mem_ideals g.stop (by omega)).mpr ⟨by omega, g.fits, g.down⟩

theorem chunk_last (hp : P ∈ chunk m n d x z) : P.s 3 = z := by
  rw [(mem_chunk.mp hp).2.1]
  rfl

theorem row_first (hp : P ∈ row m n d x) : P.s 0 = x := by
  obtain ⟨z,_,h⟩ := mem_row.mp hp
  rw [(mem_chunk.mp h).2.1]
  rfl

theorem chunk_card (m n d x z : ℕ) : (chunk m n d x z).card =
    if x*z ≤ d then (ideals (sizes m n x z) (d-x*z)).card else 0 := by
  rw [chunk]
  split
  · exact card_image_of_injective _ (by intro g g' h; simpa using h)
  · rfl

theorem row_card (m n d x : ℕ) : (row m n d x).card =
    (chunk m n d x 0).card + ((chunk m n d x 1).card + (chunk m n d x 2).card) := by
  have dis {z z' : ℕ} (ne : z ≠ z') :
      Disjoint (chunk m n d x z) (chunk m n d x z') := by
    rw [disjoint_left]
    exact fun _ h h' => ne ((chunk_last h).symm.trans (chunk_last h'))
  rw [row, card_union_of_disjoint, card_union_of_disjoint (dis (by decide))]
  exact disjoint_union_right.mpr ⟨dis (by decide), dis (by decide)⟩

theorem table_card (m n d : ℕ) :
    (table m n d).card = ∑ x ∈ Icc 1 m, (row m n d x).card := by
  rw [table, card_biUnion]
  intro x _ y _ hne
  change Disjoint (row m n d x) (row m n d y)
  rw [disjoint_left]
  exact fun _ h h' => hne ((row_first h).symm.trans (row_first h'))

theorem table_zero (_hm : 3 ≤ m) (_hn : 3 ≤ n) : (table m n 0).card = m := by
  rw [table_card]
  suffices (∑ x ∈ Icc 1 m, (row m n 0 x).card) = (Icc 1 m).card * 1 by
    simpa [Nat.card_Icc] using this
  apply sum_const_nat
  intro x hx
  rw [mem_Icc] at hx
  simp [row_card, chunk_card, ideals_zero, show x ≠ 0 by omega]

/-- When the last layer is empty, ordinary three-layer splits give 14 ideals.
The two boundary splits lose two, and a two-layer split admits only five. -/
theorem last_zero (hm : 4 ≤ m) (hn : 4 ≤ n) (hx : 1 ≤ x) (hxm : x ≤ m) :
    (chunk m n 2 x 0).card =
      if x = m then 5 else if x = 1 ∨ x = m-1 then 12 else 14 := by
  have h₀ : 0 < n := by omega
  have h₁ : 1 < n := by omega
  have hx₀ : 0 < x := by omega
  simp [chunk_card, ideals_two,sites_card,sizes,h₀,h₁,hx₀]
  by_cases h : x = m
  · simp [h, show 1 < m by omega]
  have hx' : x < m := by omega
  by_cases ha : x = 1
  · simp [ha, show 1 < m-1 by omega, show 1 ≠ m by omega, show 1 < m by omega]
    decide
  have hₓ : 1 < x := by omega
  by_cases hb : x = m-1
  · simp [hb, show 0 < m by omega,show m-(m-1) = 1 by omega, show m-1 ≠ m by omega,
          show 1 < m-1 by omega]
    decide
  simp [h, hx',hₓ,ha,hb,show 1 < m-x by omega]
  decide

theorem last_one (hm : 4 ≤ m) (hn : 4 ≤ n) (hx : 1 ≤ x) :
    (chunk m n 2 x 1).card = if x = 1 then 6 else if x = 2 then 1 else 0 := by
  rcases show x = 1 ∨ x = 2 ∨ 2 < x by omega with rfl | rfl | h
  · simp [chunk_card, ideals_one,sites_card,sizes,show 1 < m by omega,show 1 < n by omega]
  · simp [chunk_card, ideals_zero]
  · simp [chunk_card,not_le.mpr h,show x ≠ 1 by omega,show x ≠ 2 by omega]

theorem last_two (hx : 1 ≤ x) :
    (chunk m n 2 x 2).card = if x = 1 then 1 else 0 := by
  by_cases h : x = 1
  · simp [h,chunk_card,ideals_zero]
  · rw [chunk_card, if_neg (by omega), if_neg h]

/-- Express the exceptional splits as corrections to the generic contribution 14. -/
theorem row_two (hm : 4 ≤ m) (hn : 4 ≤ n) (hx : 1 ≤ x) (hxm : x ≤ m) :
    (row m n 2 x).card + (if x = m then 9 else 0) + (if x = m-1 then 2 else 0) =
      14 + (if x = 1 then 5 else 0) + (if x = 2 then 1 else 0) := by
  rw [row_card, last_zero hm hn hx hxm, last_one hm hn hx, last_two hx]
  split_ifs <;> omega

theorem table_two (hm : 4 ≤ m) (hn : 4 ≤ n) : (table m n 2).card = 14*m-5 := by
  have hc := sum_congr (rfl : Icc 1 m = Icc 1 m)
    (fun x hx => row_two hm hn (mem_Icc.mp hx).1 (mem_Icc.mp hx).2)
  have h1 : 1 ∈ Icc 1 m := mem_Icc.mpr (by omega)
  have h2 : 2 ∈ Icc 1 m := mem_Icc.mpr (by omega)
  have h3 : m-1 ∈ Icc 1 m := mem_Icc.mpr (by omega)
  have h4 : m ∈ Icc 1 m := mem_Icc.mpr (by omega)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.card_Icc,sum_ite_eq',if_pos h1,
    if_pos h2, if_pos h3, if_pos h4] at hc
  rw [table_card]
  omega

end
end BoxTwo.ProfileCount
