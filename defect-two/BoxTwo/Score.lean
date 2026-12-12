import BoxTwo.Board

/-!
# Counting covers from two linear orders

Every pair of points on successive levels is either a cover or is reversed
in exactly one coordinate. The second class is in bijection with gap cells.
-/

namespace BoxTwo
open Finset
variable {n : ℕ} {P : Profile} {p : Equiv.Perm (Fin n)} {e : Pt P.s ≃ Fin n}

theorem level_card {s : ℕ → ℕ} (f : Pt s ≃ Fin n) (l : ℕ) :
    (univ.filter (fun i => (f.symm i).l = l)).card = s l := by
  suffices (univ.filter (fun i => (f.symm i).l = l)).card = (range (s l)).card by
    rwa [card_range] at this
  apply card_bij (fun i _ => (f.symm i).k)
  · intro i hi
    rw [mem_range, ← (mem_filter.mp hi).2]
    exact (f.symm i).lt
  · intro i hi j hj hk
    exact f.symm.injective (Pt.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hk)
  · intro k hk
    exact ⟨f ⟨l,k,mem_range.mp hk⟩, by simp, by simp⟩

theorem realize_cell {s : ℕ → ℕ} (c : Bool) {i a b : ℕ} (ha : a < s i) (hb : b < s (i+1)) :
    ∃ x y : Pt s, x.l+1 = y.l ∧ cell c x y = (i,c,a,b) := by
  cases c
  · refine ⟨⟨i,s i-1-a,by omega⟩,⟨i+1,b,hb⟩,rfl,?_⟩
    simp [cell,idx]
    omega
  · refine ⟨⟨i,a,ha⟩,⟨i+1,s (i+1)-1-b,by omega⟩,rfl,?_⟩
    simp [cell,idx]
    omega

theorem cell_injective {s : ℕ → ℕ} {x y z w : Pt s} {c d : Bool}
    (h : x.l + 1 = y.l) (g : z.l + 1 = w.l) (eq : cell c x y = cell d z w) :
    x = z ∧ y = w := by
  simp only [cell, Prod.mk.injEq] at eq
  obtain ⟨hl,rfl,ha,hb⟩ := eq
  have hl' : y.l = w.l := by omega
  have hx := x.lt
  have hz := z.lt
  have hy := y.lt
  have hw := w.lt
  refine ⟨Pt.ext hl ?_, Pt.ext hl' ?_⟩
  · cases c <;> simp [idx, hl] at ha <;> rw [hl] at hx <;> omega
  · cases c <;> simp [idx, hl'] at hb <;> rw [hl'] at hy <;> omega

namespace ScoreProof

private def steps {s : ℕ → ℕ} (f : Pt s ≃ Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun z => (f.symm z.1).l + 1 = (f.symm z.2).l

private theorem count_steps (stop : ∀ i, 4 ≤ i → P.s i = 0) :
    (steps e).card = cap P.s := by
  have hm : Set.MapsTo (fun z : Fin n × Fin n => (e.symm z.1).l) ↑(steps e) ↑(range 3) := by
    intro z hz
    have hz' : (e.symm z.1).l + 1 = (e.symm z.2).l := (mem_filter.mp hz).2
    have := level_le stop (e.symm z.2)
    exact mem_range.mpr (show (e.symm z.1).l < 3 by omega)
  have hf (l : ℕ) : ((steps e).filter (fun z => (e.symm z.1).l = l)).card =
      P.s l * P.s (l+1) := by
    have h : (steps e).filter (fun z => (e.symm z.1).l = l) =
        (univ.filter fun i => (e.symm i).l = l) ×ˢ
        (univ.filter fun j => (e.symm j).l = l+1) := by
      ext ⟨i,j⟩
      simp only [steps, mem_filter, mem_univ, true_and, mem_product]
      omega
    rw [h,card_product,level_card,level_card]
  rw [card_eq_sum_card_fiberwise hm]
  simp only [hf,sum_range_succ,sum_range_zero,zero_add,cap]

private def covers (q : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun z => Cov q z.1 z.2

private def gapAt {s : ℕ → ℕ} (f : Pt s ≃ Fin n) (z : Fin n × Fin n) :=
  cell (decide (z.1 < z.2)) (f.symm z.1) (f.symm z.2)

private theorem map_gap (hx : OrderSpec P false e) (hy : OrderSpec P true (e.trans p))
    (H : Height p (fun i => (e.symm i).l))
    (i j : Fin n) (h : (i,j) ∈ steps e \ covers p) : gapAt e (i,j) ∈ P.gaps := by
  have hs : (e.symm i).l + 1 = (e.symm j).l := (mem_filter.mp (mem_sdiff.mp h).1).2
  have hne : i ≠ j := by rintro rfl; omega
  have nc : ¬ Cov p i j := fun hc => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,hc⟩)
  by_cases hij : i < j
  · have hp : p j < p i := by
      by_contra hle
      have hlt := lt_of_le_of_ne (le_of_not_gt hle) (p.injective.ne hne)
      apply nc
      refine ⟨hij,hlt,fun k hik hkj hpk hkp => ?_⟩
      have h₁ := H.rise i k hik hpk
      have h₂ := H.rise k j hkj hkp
      omega
    simp only [gapAt, decide_eq_true hij]
    exact (hy.gap _ _ hs).mp (by simpa using hp)
  · simp only [gapAt, decide_eq_false hij]
    exact (hx.gap _ _ hs).mp (by simpa using lt_of_le_of_ne (le_of_not_gt hij) hne.symm)

private theorem onto_gap
    (fits : ∀ i c a b, (i,c,a,b) ∈ P.gaps → a < P.s i ∧ b < P.s (i+1))
    (hx : OrderSpec P false e) (hy : OrderSpec P true (e.trans p))
    (H : Height p (fun i => (e.symm i).l))
    (g : Cell) (hg : g ∈ P.gaps) :
    ∃ z, ∃ _ : z ∈ steps e \ covers p, gapAt e z = g := by
  rcases g with ⟨i,c,a,b⟩
  obtain ⟨ha,hb⟩ := fits _ _ _ _ hg
  obtain ⟨x,y,hs,hcell⟩ := realize_cell c ha hb
  have hne : e x ≠ e y := e.injective.ne (by rintro rfl; omega)
  have hstep : (e x,e y) ∈ steps e := by simp [steps,hs]
  have hor : decide (e x < e y) = c ∧ ¬ Cov p (e x) (e y) := by
    cases c
    · have rev := (hx.gap _ _ hs).mpr (hcell.symm ▸ hg)
      exact ⟨decide_eq_false (not_lt_of_ge rev.le), fun h => lt_asymm h.1 rev⟩
    · have rev : p (e y) < p (e x) := (hy.gap _ _ hs).mpr (hcell.symm ▸ hg)
      have lt : e x < e y := by
        by_contra h
        have := H.rise _ _ (lt_of_le_of_ne (le_of_not_gt h) hne.symm) rev
        simp only [Equiv.symm_apply_apply] at this
        omega
      exact ⟨decide_eq_true lt, fun h => lt_asymm h.2.1 rev⟩
  exact ⟨(e x,e y),mem_sdiff.mpr ⟨hstep,fun h => hor.2 (mem_filter.mp h).2⟩,
    by simpa only [gapAt,hor.1,Equiv.symm_apply_apply] using hcell⟩

end ScoreProof
open ScoreProof

theorem rep_score
    (stop : ∀ i, 4 ≤ i → P.s i = 0)
    (fits : ∀ i c a b, (i,c,a,b) ∈ P.gaps → a < P.s i ∧ b < P.s (i+1))
    (hx : OrderSpec P false e) (hy : OrderSpec P true (e.trans p))
    (H : Height p (fun i => (e.symm i).l)) :
    cap P.s = b p + P.gaps.card := by
  have hd : (steps e \ covers p).card = P.gaps.card := by
    refine card_bij (fun z _ => gapAt e z) (fun z => map_gap hx hy H z.1 z.2) ?_
      (onto_gap fits hx hy H)
    intro u hu v hv huv
    have hs : (e.symm u.1).l + 1 = (e.symm u.2).l := (mem_filter.mp (mem_sdiff.mp hu).1).2
    have ht : (e.symm v.1).l + 1 = (e.symm v.2).l := (mem_filter.mp (mem_sdiff.mp hv).1).2
    obtain ⟨h₁,h₂⟩ := cell_injective hs ht huv
    exact Prod.ext (e.symm.injective h₁) (e.symm.injective h₂)
  have sub : covers p ⊆ steps e :=
    fun z hz => mem_filter.mpr ⟨mem_univ _,H.step _ _ (mem_filter.mp hz).2⟩
  rw [← count_steps (e := e) stop, ← hd, card_sdiff_of_subset sub]
  exact (Nat.add_sub_of_le (card_le_card sub)).symm

end BoxTwo
