module

public import Draft.Core.RunLift

@[expose] public section

/-!
# Uniqueness of incident second requests

With its two requested arcs removed, a beta square has two retained
neighbours at each port of the first arc. These four neighbours are
pairwise distinct. A second beta square at the same ports either requests
a disjoint pair, the same pair, or a pair that is already adjacent.
-/

namespace Seven
namespace RunTable

open PairTable

variable {V : Type*} [DecidableEq V] {A : Finset (V × V)} {e f g : V × V}

omit [DecidableEq V] in
theorem Through.right {x z y : V} (p : Through A x z y) : Nb A z y :=
  p.elim (fun h => Or.inl h.2) (fun h => Or.inr h.1)

private theorem two_neighbours (o : Oriented A) {r a b c : V} (bound : deg A r ≤ 2) (ab : a ≠ b)
    (ra : Nb A r a) (rb : Nb A r b) (rc : Nb A r c) : c = a ∨ c = b := by
  by_contra! miss
  have three : 2 < (nbs A r).card := Finset.two_lt_card.2
    ⟨a, mem_nbs.2 ra, b, mem_nbs.2 rb, c, mem_nbs.2 rc, ab, miss.1.symm, miss.2.symm⟩
  rw [← deg_eq_card_nbs o] at three
  omega

/-- The common endpoint of the two second requests must play the same role
in each square. Changing the other endpoint then requests an existing edge. -/
theorem BetaSquare.unique_incident (beta : BetaSquare A e f) (other : BetaSquare A e g)
    (o : Oriented A) (left : deg A e.1 ≤ 2) (right : deg A e.2 ≤ 2)
    (clear : ¬ Nb A g.1 g.2) (touch : ¬ Apart f g) : f = g := by
  obtain ⟨z, w, nd, ey, fx, p, q⟩ := beta
  obtain ⟨_, _, _, ey', fx', _, _⟩ := other
  have rz : Nb A e.1 z := p.left
  have qw : Nb A e.2 w := q.left
  have vz := p.right
  have yw := q.right
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  have atR := two_neighbours o left (a := f.2) (b := z) (by grind) (Nb.of_mem ey) rz (Nb.of_mem ey')
  have atQ := two_neighbours o right (a := f.1) (b := w) (by grind) (Nb.of_mem' fx) qw (Nb.of_mem' fx')
  rcases atR with yr | yr <;> rcases atQ with vr | vr
  · exact Prod.ext vr.symm yr.symm
  · exact False.elim (clear (by simpa only [yr, vr] using yw))
  · exact False.elim (clear (by simpa only [yr, vr] using vz.symm))
  · apply False.elim
    apply touch
    unfold Apart
    grind

omit [DecidableEq V] in
/-- Two overlapping intended requests with different remote endpoints use
different ordered pairs and fail the separation condition. -/
theorem consecutive_requests {x y z : V} (xz : x ≠ z) (old : f = (x,y) ∨ f = (y,x))
    (next : g = (y,z) ∨ g = (z,y)) : ¬ Apart f g ∧ f ≠ g := by
  rcases old with rfl | rfl <;> rcases next with rfl | rfl <;>
    simp only [Apart] <;> grind

/-- The two beta outcomes required when both of the first and third tree
vertices are pure are incompatible. This permits either sign on the arcs. -/
theorem Detours.incompatible {G : Finset (ℕ × ℕ)} {X : Finset ℕ} {e f g : ℕ × ℕ}
    {h k : Fin 4 → ℕ} (base : Detours G X e f h) (next : Detours G X e g k)
    (o : Oriented G) (d : Subcubic G) (girth : Girth5 G) (touch : ¬ Apart f g) (ne : f ≠ g)
    (B : BetaSquare (del G X) e f) (C : BetaSquare (del G X) e g) : False := by
  have r := deg_del_le_two o d base.exterior.1 (base.inside 0) base.first.start
  have q := deg_del_le_two o d base.exterior.2.1 (base.inside 1) base.first.finish.symm
  have clear := next.second.separated girth
    (fun eq => next.exterior.2.2.1 (eq.symm ▸ next.inside 3))
    (fun eq => next.exterior.2.2.2 (eq ▸ next.inside 2))
  exact ne (B.unique_incident C (o.del X) r q (fun edge => clear.2 (edge.mono del_subset)) touch)

end RunTable
end Seven
