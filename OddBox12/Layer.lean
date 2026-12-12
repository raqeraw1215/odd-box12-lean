import OddBox12.Graph
import OddBox12.Order

/-! Counting covers and orienting the unique missing edge by position. -/

namespace OddBox12

instance covDecidable {n : ℕ} (p : Equiv.Perm (Fin n)) : DecidableRel (Cov p) :=
  fun i j => by unfold Cov; infer_instance

/-- Every ordered pair in the filter is counted once, with its smaller index first. -/
def b {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun z : Fin n × Fin n => Cov p z.1 z.2)).card

def Sizes (r m l : ℕ) : Prop :=
  (m = r ∧ l = r+1) ∨ (m = r+1 ∧ l = r)

variable {r : ℕ} {p : Equiv.Perm (Fin (2*r+1))}
  {A B C D : Finset (Fin (2*r+1))} {x y u v : Fin (2*r+1)}

private theorem normalized (f : Frame p A B x y)
    (ha : A.card = r) (hb : B.card = r+1) : NearGraph (Cov p) A B x y :=
  ⟨ha, hb, f.part, f.left, f.right, f.edges⟩

theorem on_layer (hr : 3 ≤ r) :
    b p = r*(r+1)-1 ↔ ∃ A B x y, Frame p A B x y ∧ x < y ∧ Sizes r A.card B.card := by
  have ord : ∀ i j, Cov p i j → i < j := fun _ _ h => h.1
  constructor
  · intro cnt
    have tri : ∀ i j k, Cov p i j → Cov p j k → ¬ Cov p i k :=
      fun _ j _ ij jk ik => ik.2.2 j ij.1 jk.1 ij.2.1 jk.2.1
    obtain ⟨A, B, x, y, ha, hb, part, hx, hy, edges⟩ := near_graph hr (Cov p) ord tri cnt
    have f : Frame p A B x y := ⟨part, hx, hy, edges⟩
    rcases lt_or_gt_of_ne (f.excl hx hy) with h | h
    · exact ⟨A, B, x, y, f, h, .inl ⟨ha, hb⟩⟩
    · exact ⟨B, A, y, x, f.swap, h, .inr ⟨hb, ha⟩⟩
  · rintro ⟨A, B, x, y, f, _, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩
    · exact count_of_near_graph (Cov p) ord (normalized f ha hb)
    · exact count_of_near_graph (Cov p) ord (normalized f.swap hb ha)

theorem oriented_unique (hr : 3 ≤ r) (f : Frame p A B x y) (g : Frame p C D u v)
    (h : x < y) (k : u < v) (s : Sizes r A.card B.card) (t : Sizes r C.card D.card) :
    A = C ∧ B = D ∧ x = u ∧ y = v := by
  rcases s with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases t with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · exact near_graph_unique hr (normalized f ha hb) (normalized g hc hd)
  · obtain ⟨_, _, e, e'⟩ := near_graph_unique hr (normalized f ha hb) (normalized g.swap hd hc)
    omega
  · obtain ⟨_, _, e, e'⟩ := near_graph_unique hr (normalized f.swap hb ha) (normalized g hc hd)
    omega
  · obtain ⟨f₁, f₂, e, e'⟩ := near_graph_unique hr (normalized f.swap hb ha) (normalized g.swap hd hc)
    exact ⟨f₂, f₁, e', e⟩

end OddBox12
