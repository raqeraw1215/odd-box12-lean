import OddBox12.Chain
import OddBox12.Construct
import OddBox12.Gap
import OddBox12.Layer

/-! Codes for the exceptional pair. For an inversion we first normalize
to consecutive values. The other case is obtained by inversion of the
permutation. The sign of t - (m-1) selects which outside block is used. -/

namespace OddBox12
namespace Classification

abbrev Key (r : ℕ) := Bool × Fin (2*r)
abbrev Code (r : ℕ) := Bool ⊕ (Key r ⊕ Key r)

def size (r : ℕ) (d : Bool) : ℕ := if d then r+1 else r

variable {r : ℕ} {p q : Equiv.Perm (Fin (2*r+1))}
  {d d' : Bool} {k k' : Key r} {c c' : Code r}

theorem dims (r : ℕ) (d : Bool) : Sizes r (size r d) (size r (!d)) := by
  cases d <;> simp [size, Sizes]

theorem pick_size {m l : ℕ} (s : Sizes r m l) :
    ∃ d, m = size r d ∧ l = size r (!d) := by
  rcases s with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem size_inj (e : size r d = size r d') : d = d' := by
  cases d <;> cases d' <;> simp [size] at *

def Chain (r : ℕ) (d : Bool) (p : Equiv.Perm (Fin (2*r+1))) : Prop :=
  ∃ A B x y, Frame p A B x y ∧ A.card = size r d ∧ B.card = size r (!d) ∧
    x < y ∧ p x < p y

def Gap (r : ℕ) (k : Key r) (p : Equiv.Perm (Fin (2*r+1))) : Prop :=
  ∃ A B x y, Frame p A B x y ∧ A.card = size r k.1 ∧ B.card = size r (!k.1) ∧
    x.val = k.2.val - (size r k.1 - 1) ∧
    y.val + (size r k.1 - 1 - k.2.val) + 1 = 2*r+1 ∧ (p y).val + 1 = (p x).val

def Represents (r : ℕ) : Code r → Equiv.Perm (Fin (2*r+1)) → Prop
  | .inl d, p => Chain r d p
  | .inr (.inl k), p => Gap r k p
  | .inr (.inr k), p => Gap r k p.symm

private theorem chain_exists (hr : 3 ≤ r) (d : Bool) : ∃ p, Chain r d p := by
  have s := dims r d
  unfold Sizes at s
  have e : size r d + size r (!d) = 2*r+1 := by omega
  have a := makeChain (size r d) (size r (!d)) (by omega) (by omega)
  rw [e] at a
  exact a

private theorem gap_exists (hr : 3 ≤ r) (k : Key r) : ∃ p, Gap r k p := by
  have s := dims r k.1
  unfold Sizes at s
  have e : size r k.1 + size r (!k.1) = 2*r+1 := by omega
  have a := makeGap (size r k.1) (size r (!k.1))
    (k.2.val - (size r k.1 - 1)) (size r k.1 - 1 - k.2.val)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [e] at a
  exact a

theorem exists_perm (hr : 3 ≤ r) (c : Code r) : ∃ p, Represents r c p := by
  rcases c with d | (k | k)
  · exact chain_exists hr d
  · exact gap_exists hr k
  · obtain ⟨p,hp⟩ := gap_exists hr k
    exact ⟨p.symm, hp⟩

private theorem same_gap (hp : Gap r k p) (hq : Gap r k q) : p = q := by
  obtain ⟨A,B,x,y,f,ha,_,hx,hy,e⟩ := hp
  obtain ⟨C,D,u,v,g,hc,_,hu,hv,e'⟩ := hq
  have xu : x = u := by omega
  have yv : y = v := by omega
  subst u v
  exact gap_unique f g e e' (ha.trans hc.symm)

theorem same_perm (hp : Represents r c p) (hq : Represents r c q) : p = q := by
  rcases c with d | (k | k)
  · obtain ⟨_,_,_,_,f,ha,_,h,t⟩ := hp
    obtain ⟨_,_,_,_,g,hc,_,h',t'⟩ := hq
    exact chain_unique f g h h' t t' (ha.trans hc.symm)
  · exact same_gap hp hq
  · exact congrArg Equiv.symm (same_gap (p := p.symm) (q := q.symm) hp hq)

variable {A B : Finset (Fin (2*r+1))} {x y : Fin (2*r+1)}

private theorem gap_key (f : Frame p A B x y) (s : Sizes r A.card B.card)
    (e : (p y).val + 1 = (p x).val) : ∃ k, Gap r k p := by
  obtain ⟨d,ha,hb⟩ := pick_size s
  have hs := f.gapSides e
  have hbnd := f.gapBounds e
  unfold Sizes at s
  let t : Fin (2*r) := ⟨A.card - 1 + x.val - (2*r - y.val), by omega⟩
  have et : t.val = A.card - 1 + x.val - (2*r - y.val) := rfl
  refine ⟨(d,t), A,B,x,y,f,ha,hb,?_,?_,e⟩
  · change x.val = t.val - (size r d - 1)
    omega
  · change y.val + (size r d - 1 - t.val) + 1 = 2*r+1
    omega

private theorem inverse_sizes (s : Sizes r A.card B.card) (p : Equiv.Perm (Fin (2*r+1))) :
    Sizes r (B.map p.toEmbedding).card (A.map p.toEmbedding).card := by
  simp only [Finset.card_map]
  unfold Sizes at *
  omega

theorem exists_code (hr : 3 ≤ r) (h : b p = r*(r+1)-1) : ∃ c, Represents r c p := by
  obtain ⟨A,B,x,y,f,xy,s⟩ := (on_layer hr).mp h
  rcases lt_or_gt_of_ne (p.injective.ne xy.ne) with k | k
  · obtain ⟨d,ha,hb⟩ := pick_size s
    exact ⟨.inl d, show Chain r d p from ⟨A,B,x,y,f,ha,hb,xy,k⟩⟩
  · have sz := s
    unfold Sizes at sz
    rcases f.oneConsecutive (by omega) (by omega) xy k with e | e
    · obtain ⟨j,hj⟩ := gap_key f s e
      exact ⟨.inr (.inl j), hj⟩
    · obtain ⟨j,hj⟩ := gap_key f.inverse.swap (inverse_sizes s p) (by simpa)
      exact ⟨.inr (.inr j), hj⟩

private theorem chain_inj (hr : 3 ≤ r) (h : Chain r d p) (h' : Chain r d' p) : d = d' := by
  obtain ⟨A,B,x,y,f,ha,hb,hxy,_⟩ := h
  obtain ⟨C,D,u,v,g,hc,hd,huv,_⟩ := h'
  obtain ⟨e,_,_,_⟩ := oriented_unique hr f g hxy huv
    (by rw [ha,hb]; exact dims r d) (by rw [hc,hd]; exact dims r d')
  exact size_inj (by rw [← ha,← hc,e])

private theorem gap_inj (hr : 3 ≤ r) (h : Gap r k p) (h' : Gap r k' p) : k = k' := by
  obtain ⟨A,B,x,y,f,ha,hb,hx,hy,e⟩ := h
  obtain ⟨C,D,u,v,g,hc,hd,hu,hv,e'⟩ := h'
  obtain ⟨eqA,_,eqx,eqy⟩ := oriented_unique hr f g (f.gapOrder e) (g.gapOrder e')
    (by rw [ha,hb]; exact dims r k.1) (by rw [hc,hd]; exact dims r k'.1)
  have ed : k.1 = k'.1 := size_inj (r := r) (by rw [← ha,← hc,eqA])
  rw [← ed] at hu hv
  exact Prod.ext ed (by omega)

/-- These three cases are distinguished by comparisons of the missing endpoints alone. -/
private def family (r : ℕ) : Code r → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private def readFamily (p : Equiv.Perm (Fin (2*r+1))) (x y : Fin (2*r+1)) : ℕ :=
  if p x < p y then 0 else if (p y).val + 1 = (p x).val then 1 else 2

private theorem locate (hr : 3 ≤ r) (h : Represents r c p) :
    ∃ A B x y, Frame p A B x y ∧ x < y ∧ Sizes r A.card B.card ∧
    readFamily p x y = family r c := by
  rcases c with d | (k | k)
  · obtain ⟨A,B,x,y,f,ha,hb,hxy,k⟩ := h
    exact ⟨A,B,x,y,f,hxy,by rw [ha,hb]; exact dims r d, by simp [readFamily,k,family]⟩
  · obtain ⟨A,B,x,y,f,ha,hb,_,_,e⟩ := h
    refine ⟨A,B,x,y,f,f.gapOrder e, by rw [ha,hb]; exact dims r k.1, ?_⟩
    have lt : ¬ p x < p y := by omega
    simp [readFamily,lt,e,family]
  · change Gap r k p.symm at h
    obtain ⟨A,B,x,y,f,ha,hb,_,_,e⟩ := h
    have s : Sizes r A.card B.card := by rw [ha,hb]; exact dims r k.1
    have t := inverse_sizes s p.symm
    unfold Sizes at s
    have wide := f.gapWide e (by omega) (by omega) (by omega)
    refine ⟨_,_,_,_,f.inverse.swap, ?_,t,?_⟩
    · change p.symm y < p.symm x
      omega
    · simp only [readFamily, Equiv.apply_symm_apply, family]
      split_ifs <;> omega

theorem in_layer (hr : 3 ≤ r) (h : Represents r c p) : b p = r*(r+1)-1 := by
  obtain ⟨A,B,x,y,f,hxy,s,_⟩ := locate hr h
  exact (on_layer hr).mpr ⟨A,B,x,y,f,hxy,s⟩

theorem same_code (hr : 3 ≤ r) (h : Represents r c p) (h' : Represents r c' p) : c = c' := by
  obtain ⟨_,_,x,y,f,hxy,s,t⟩ := locate hr h
  obtain ⟨_,_,u,v,g,huv,s',t'⟩ := locate hr h'
  obtain ⟨_,_,ex,ey⟩ := oriented_unique hr f g hxy huv s s'
  subst u v
  have eq := t.symm.trans t'
  rcases c with d | (k | k) <;> rcases c' with d' | (k' | k') <;> simp [family] at eq
  · exact congrArg Sum.inl (chain_inj hr h h')
  · exact congrArg Sum.inr (congrArg Sum.inl (gap_inj hr h h'))
  · exact congrArg Sum.inr (congrArg Sum.inr (gap_inj hr (p := p.symm) h h'))

end Classification
end OddBox12
