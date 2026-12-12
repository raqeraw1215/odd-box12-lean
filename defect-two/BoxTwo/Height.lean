import BoxTwo.Basic

/-!
# Heights from a dominating edge

If the cover graph has a dominating edge u → v, every point lies immediately
below u, immediately below v, immediately above u or immediately above v.
Assign provisional heights 0, 1, 2, 3 in that order. The two inner heights
are occupied by u and v. Subtract the minimum to obtain a canonical height.
-/

namespace BoxTwo

variable {n : ℕ} {p : Equiv.Perm (Fin n)} {u v : Fin n} {h k : Fin n → ℕ}

namespace HeightProof

private def Both (p : Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  i < j ∧ p i < p j

private theorem Both.trans {i j t : Fin n} (a : Both p i j) (b : Both p j t) :
    Both p i t := ⟨a.1.trans b.1, a.2.trans b.2⟩

private theorem inc {i j : Fin n} (a : Cov p i j) : Both p i j := ⟨a.1, a.2.1⟩

private theorem skip {i j t : Fin n} (e : Cov p i j) (a : Both p i t) (b : Both p t j) :
    False := e.2.2 t a.1 b.1 a.2 b.2

private def Levels (p : Equiv.Perm (Fin n)) (u v : Fin n) (h : Fin n → ℕ) : Prop :=
  ∀ i, (h i = 0 ∧ Cov p i u) ∨ (h i = 1 ∧ Cov p i v) ∨
    (h i = 2 ∧ Cov p u i) ∨ (h i = 3 ∧ Cov p v i)

private theorem raw (a : ∀ i, Cov p i u ∨ Cov p i v ∨ Cov p u i ∨ Cov p v i) :
    ∃ h, Levels p u v h := by
  classical
  let h := fun i => if Cov p i u then 0 else if Cov p i v then 1 else if Cov p u i then 2 else 3
  refine ⟨h, ?_⟩
  intro i
  have ha := a i
  dsimp [h]
  split_ifs <;> simp_all

private theorem rise (uv : Cov p u v) (a : Levels p u v h)
    (i j : Fin n) (g : Both p i j) : h i < h j := by
  rcases a i with ⟨hi, ei⟩ | ⟨hi, ei⟩ | ⟨hi, ei⟩ | ⟨hi, ei⟩ <;>
    rcases a j with ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨hj, ej⟩ <;>
    rw [hi, hj] <;> first | decide | exfalso
  · exact skip ei g (inc ej)
  · exact skip ei g ((inc ej).trans (inc uv))
  · exact skip ei g (inc ej)
  · exact lt_asymm ei.1 (g.1.trans ej.1)
  · exact skip uv (inc ei) (g.trans (inc ej))
  · exact skip ej (inc ei) g
  · exact lt_asymm ei.1 (g.1.trans (ej.1.trans uv.1))
  · exact lt_asymm ei.1 (g.1.trans ej.1)
  · exact skip ej (inc uv) ((inc ei).trans g)
  · exact skip ej (inc ei) g

private theorem bridge (uv : Cov p u v) (a : Levels p u v h)
    (i j : Fin n) (g : h i + 2 ≤ h j) : ∃ t, Both p i t ∧ Both p t j := by
  rcases a i with ⟨hi, ei⟩ | ⟨hi, ei⟩ | ⟨hi, ei⟩ | ⟨hi, ei⟩ <;>
    rcases a j with ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨hj, ej⟩ <;>
    rw [hi, hj] at g <;> try omega
  · exact ⟨u, inc ei, inc ej⟩
  · exact ⟨u, inc ei, (inc uv).trans (inc ej)⟩
  · exact ⟨v, inc ei, inc ej⟩

private theorem shift (uv : Cov p u v) (a : Levels p u v h)
    {c : ℕ} (hc : ∃ i, h i = c) (least : ∀ i, c ≤ h i) :
    Height p (fun i => h i - c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hc
    exact ⟨i, by simp [hi]⟩
  · intro i
    rcases a i with hi | hi | hi | hi <;> have := hi.1 <;> omega
  · intro i j hij hval
    have := rise uv a i j ⟨hij, hval⟩
    have := least i
    omega
  · intro i j hgap
    have := least i
    obtain ⟨t, hit, htj⟩ := bridge uv a i j (by omega)
    exact hit.trans htj
  · intro i j e
    have := rise uv a i j (inc e)
    have := least i
    suffices h j < h i + 2 by omega
    by_contra hg
    obtain ⟨t, hit, htj⟩ := bridge uv a i j (by omega)
    exact skip e hit htj

end HeightProof

open HeightProof

theorem height_exists (hp : Anchor p) : ∃ h, Height p h := by
  obtain ⟨u, v, uv, touch⟩ := hp
  obtain ⟨g, a⟩ := raw touch
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ g ⟨u, Finset.mem_univ u⟩
  exact ⟨_, shift uv a ⟨i, rfl⟩ (fun j => hi j (Finset.mem_univ j))⟩

theorem height_unique (hp : Anchor p) (H : Height p h) (K : Height p k) : h = k := by
  obtain ⟨u, v, uv, touch⟩ := hp
  have hu := H.step _ _ uv
  have ku := K.step _ _ uv
  have e : ∀ i, h i + k u = k i + h u := by
    intro i
    rcases touch i with a | a | a | a <;>
      have := H.step _ _ a <;> have := K.step _ _ a <;> omega
  obtain ⟨x, hx⟩ := H.zero
  obtain ⟨y, hy⟩ := K.zero
  funext i
  have := e x
  have := e y
  have := e i
  omega

theorem Height.full (H : Height p h) (hp : Anchor p) {j : ℕ} {i : Fin n}
    (hi : j ≤ h i) : ∃ t, h t = j := by
  obtain ⟨u, v, uv, touch⟩ := hp
  obtain ⟨z, hz⟩ := H.zero
  have huv := H.step _ _ uv
  have hu : h u ≤ 1 := by
    rcases touch z with a | a | a | a <;> have := H.step _ _ a <;> omega
  have hv : h i ≤ h v + 1 := by
    rcases touch i with a | a | a | a <;> have := H.step _ _ a <;> omega
  have he : h z = j ∨ h u = j ∨ h v = j ∨ h i = j := by omega
  rcases he with e | e | e | e
  · exact ⟨z, e⟩
  · exact ⟨u, e⟩
  · exact ⟨v, e⟩
  · exact ⟨i, e⟩

theorem Height.one (H : Height p h) (hp : Anchor p) : ∃ t, h t = 1 := by
  obtain ⟨u, v, uv, _⟩ := id hp
  exact H.full hp (i := v) (by have := H.step _ _ uv; omega)

end BoxTwo
