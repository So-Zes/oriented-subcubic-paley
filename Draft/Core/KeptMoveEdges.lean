module

public import Draft.Core.MoveContacts

@[expose] public section

/-!
# Original shore incidences of a retained pin arm

At an ordinary pinned arm both exterior edges survive. At a converted
run only the edge to its original exterior port survives; the edge to
the other arm meets the residual mark, and the other edge meets its path
site. The two cases are read directly from the original three-neighbour
stars.
-/

namespace Seven.LegMove

open Finset

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} {m : LegMove} {e : ℕ × ℕ}

private theorem in_star {A : ArcPin.ArcSet} (o : Oriented G) {z u v w : ℕ}
    (star : Star G z u v w) (toward : (v,z) ∈ G) (away : (z,w) ∈ G) (eG : e ∈ G)
    (touch : e.1 = z ∨ e.2 = z) (remote : e.1 ≠ u ∧ e.2 ≠ u)
    (first : e = (v,z) → e ∈ A) (last : e = (z,w) → e ∈ A) : e ∈ A := by
  rcases e with ⟨a,b⟩
  change a = z ∨ b = z at touch
  rcases touch with ha | hb
  · subst a
    rcases (star.nb b).1 (Nb.of_mem eG) with eu | ev | ew
    · exact (remote.2 eu).elim
    · exact (o _ _ eG (ev.symm ▸ toward)).elim
    · exact last (Prod.ext rfl ew)
  · subst b
    rcases (star.nb a).1 (Nb.of_mem' eG) with eu | ev | ew
    · exact (remote.1 eu).elim
    · exact first (Prod.ext ev rfl)
    · exact (o _ _ eG (ew.symm ▸ away)).elim

theorem Valid.pinned_edge (move : m.Valid G K X) (o : Oriented G) (s : Bool) (arc : e ∈ G)
    (touch : e.1 = (m.pin s).middle ∨ e.2 = (m.pin s).middle)
    (outside₁ : e.1 ≠ m.firstSite ∧ e.2 ≠ m.firstSite)
    (outside₂ : e.1 ≠ m.lastSite ∧ e.2 ≠ m.lastSite)
    (residual : ∀ c, m.residual (some s) = some c → e.1 ≠ c.arm ∧ e.2 ≠ c.arm) :
    e ∈ (m.pin s).arcs := by
  rcases move.shape with ⟨eq,_,_,_,star⟩ | ⟨run,left,right⟩
  · rw [pin,ite_eq_left eq] at touch ⊢
    apply in_star o star move.incoming (eq.symm ▸ move.outgoing) arc touch outside₁
    · rintro rfl
      simp [ArcPin.arcs,ArcPin.leg]
    · rintro rfl
      simp [ArcPin.arcs,ArcPin.leg]
  · have ne := o.ne run.middle
    cases s with
    | false =>
      have removed := residual ⟨m.firstSite,m.left,m.first,m.last⟩ (by simp [LegMove.residual,ne])
      simp only [pin,ite_eq_right ne,Bool.false_eq_true,ite_false] at touch ⊢
      apply in_star o right run.middle move.outgoing arc touch outside₂
      · intro eq
        exact (removed.1 (congrArg Prod.fst eq)).elim
      · rintro rfl
        simp [ArcPin.arcs,ArcPin.leg]
    | true =>
      have removed := residual ⟨m.lastSite,m.first,m.last,m.right⟩ (by simp [LegMove.residual,ne])
      simp only [pin,ite_eq_right ne,ite_true] at touch ⊢
      apply in_star o left.swap move.incoming run.middle arc touch outside₁
      · rintro rfl
        simp [ArcPin.arcs,ArcPin.leg]
      · intro eq
        exact (removed.2 (congrArg Prod.snd eq)).elim

end Seven.LegMove
