module

public import Draft.Core.LegMove
public import Draft.Core.GateFamilies

@[expose] public section

/-!
# The gate associated with any selection of physical moves

The old shore arc determines which moves belong to a cluster. Multiple
moves having the same shore arc are all included. Their actual stars
supply the private pieces and the exterior incidences of the gate.
-/

namespace Seven

open Finset

namespace LegMove

def gate (m : LegMove) (G : ArcPin.ArcSet) : GatePiece :=
  if m.first = m.last then .mark m.left m.first m.right m.firstSite (dir G m.first m.firstSite)
  else .run m.left m.first m.last m.right m.firstSite m.lastSite

@[simp] theorem inner_gate (m : LegMove) (G : ArcPin.ArcSet) : (m.gate G).inner = m.arms := by
  by_cases eq : m.first = m.last <;> simp [gate,arms,GatePiece.inner,eq]

private theorem capture {G A : ArcPin.ArcSet} (o : Oriented G) (sub : A ⊆ G) {x y u v w : ℕ}
    (star : Star G x u v w) (nu : Nb A x u) (nv : Nb A x v) (nw : Nb A x w) {s : Bool}
    (edge : SArc G s x y) : SArc A s x y := by
  have near : Nb A x y := ((star.nb _).1 edge.nb).elim (fun eq => eq.symm ▸ nu)
    (fun h => h.elim (fun eq => eq.symm ▸ nv) (fun eq => eq.symm ▸ nw))
  obtain ⟨t,hit⟩ := nb_iff_sarc.1 near
  exact (edge.unique o (hit.mono sub)).symm ▸ hit

private theorem leg_exists {G : ArcPin.ArcSet} {x y : ℕ} {s : Bool} (dirn : SArc G s x y) :
    ArcPin.leg x y s ∈ G := by cases s <;> exact dirn

private theorem mark_star {G : ArcPin.ArcSet} {q a r w : ℕ} {s : Bool} (o : Oriented G)
    (star : Star G a w q r) (qa : (q,a) ∈ G) (ar : (a,r) ∈ G) (aw : SArc G s a w) :
    ∀ e ∈ G, e.1 = a ∨ e.2 = a → e ∈ (GatePiece.mark q a r w s).arcs := by
  let A := (GatePiece.mark q a r w s).arcs
  have sub : A ⊆ G := insert_subset qa (insert_subset ar (singleton_subset_iff.2 (leg_exists aw)))
  have nw : Nb A a w := by cases s <;> simp [A,GatePiece.arcs,ArcPin.leg,Nb]
  have nq : Nb A a q := Or.inr (mem_insert_self ..)
  have nr : Nb A a r := Or.inl (mem_insert_of_mem (mem_insert_self ..))
  rintro ⟨x,y⟩ hit near
  change x = a ∨ y = a at near
  rcases near with hx | hy
  · subst x
    exact sarc_true.1 (capture o sub star nw nq nr (sarc_true.2 hit))
  · subst y
    exact sarc_false.1 (capture o sub star nw nq nr (sarc_false.2 hit))

private theorem run_star {G : ArcPin.ArcSet} {q a b r u v : ℕ} (o : Oriented G)
    (left : Star G a u b q) (right : Star G b v a r) (qa : (q,a) ∈ G) (ab : (a,b) ∈ G)
    (br : (b,r) ∈ G) (au : (a,u) ∈ G) (vb : (v,b) ∈ G) :
    ∀ e ∈ G, (e.1 = a ∨ e.1 = b) ∨ (e.2 = a ∨ e.2 = b) → e ∈ (GatePiece.run q a b r u v).arcs := by
  let A := (GatePiece.run q a b r u v).arcs
  have sub : A ⊆ G := insert_subset qa (insert_subset ab (insert_subset br
    (insert_subset au (singleton_subset_iff.2 vb))))
  have left_hit {s y} (hit : SArc G s a y) : SArc A s a y :=
    capture o sub left (by simp [A,GatePiece.arcs,Nb]) (by simp [A,GatePiece.arcs,Nb])
      (by simp [A,GatePiece.arcs,Nb]) hit
  have right_hit {s y} (hit : SArc G s b y) : SArc A s b y :=
    capture o sub right (by simp [A,GatePiece.arcs,Nb]) (by simp [A,GatePiece.arcs,Nb])
      (by simp [A,GatePiece.arcs,Nb]) hit
  rintro ⟨x,y⟩ hit near
  change (x = a ∨ x = b) ∨ (y = a ∨ y = b) at near
  rcases near with (ha | hb) | (ha | hb)
  · subst x; exact sarc_true.1 (left_hit (sarc_true.2 hit))
  · subst x; exact sarc_true.1 (right_hit (sarc_true.2 hit))
  · subst y; exact sarc_false.1 (left_hit (sarc_false.2 hit))
  · subst y; exact sarc_false.1 (right_hit (sarc_false.2 hit))

variable {m : LegMove} {G : ArcPin.ArcSet} {K X : Finset ℕ}

def Valid.gateContact (h : m.Valid G K X) (o : Oriented G) (clean : NoGoodRun G K) :
    GateContact G (X \ K) := by
  refine ⟨m.gate G,?_,?_,?_,?_⟩
  · rcases h.shape with ⟨eq,_,uIn,aOut,_⟩ | ⟨run,_,_⟩
    · rw [gate,ite_eq_left eq]
      change _ ≠ _ ∧ _ ≠ _ ∧ _ ≠ _
      exact ⟨fun e => h.leftOut (e.symm ▸ h.firstIn),fun e => h.rightOut (e.symm ▸ h.firstIn),
        fun e => aOut (e ▸ uIn)⟩
    · have ne := o.ne run.middle
      rw [gate,ite_eq_right ne]
      exact ⟨ne,fun e => h.leftOut (e.symm ▸ h.firstIn),fun e => h.leftOut (e.symm ▸ h.lastIn),
        fun e => h.rightOut (e.symm ▸ h.firstIn),fun e => h.rightOut (e.symm ▸ h.lastIn),
        fun e => run.leftOut (e ▸ run.leftIn),fun e => run.rightOut (e ▸ run.leftIn),
        fun e => run.leftOut (e ▸ run.rightIn),fun e => run.rightOut (e ▸ run.rightIn)⟩
  · rw [inner_gate]
    intro x hx
    refine mem_sdiff.2 ⟨h.removed hx,?_⟩
    rcases h.shape with ⟨eq,_,_,aOut,_⟩ | ⟨run,_,_⟩
    · have ha : x = m.first := by simpa [arms,← eq] using hx
      exact ha.symm ▸ aOut
    · rcases mem_insert.1 hx with ha | hb
      exacts [ha.symm ▸ run.leftOut,(mem_singleton.1 hb).symm ▸ run.rightOut]
  · intro x hx near
    obtain ⟨xIn,xOut⟩ := mem_sdiff.1 hx
    have xq : x ≠ m.left := fun eq => h.leftOut (eq ▸ xIn)
    have xr : x ≠ m.right := fun eq => h.rightOut (eq ▸ xIn)
    rcases h.shape with ⟨eq,_,uIn,_,_⟩ | ⟨run,_,_⟩
    · have xu : x ≠ m.firstSite := fun eq => xOut (eq.symm ▸ uIn)
      cases sg : dir G m.first m.firstSite <;>
        simpa [gate,ite_eq_left eq,GatePiece.arcs,GatePiece.inner,supp_insert,ArcPin.leg,sg,xq,xr,xu] using near
    · have xu : x ≠ m.firstSite := fun eq => xOut (eq.symm ▸ run.leftIn)
      have xv : x ≠ m.lastSite := fun eq => xOut (eq.symm ▸ run.rightIn)
      simpa [gate,o.ne run.middle,GatePiece.arcs,GatePiece.inner,supp_insert,xq,xr,xu,xv,or_comm,or_left_comm] using near
  · intro e he near
    rcases h.shape with ⟨eq,_,_,_,star⟩ | ⟨run,left,right⟩
    · rw [gate,ite_eq_left eq] at near ⊢
      exact mark_star o star h.incoming (eq.symm ▸ h.outgoing) (sarc_dir star.nb₁) e he
        (by simpa [GatePiece.inner] using near)
    · rw [gate,ite_eq_right (o.ne run.middle)] at near ⊢
      exact run_star o left right h.incoming run.middle h.outgoing (run.site_directions clean).1
        (run.site_directions clean).2 e he (by simpa [GatePiece.inner] using near)

end LegMove

namespace MoveFamily

variable {G : ArcPin.ArcSet} {K X : Finset ℕ} (F : MoveFamily G K X)

/-- The gate formed by all moves whose old arc occurs in this cluster. -/
def clusterGate (o : Oriented G) (clean : NoGoodRun G K) (C : ArcPin.ArcSet) : GateArms G :=
  GateContact.assemble (F.moves.attach.filter fun m => m.val.old ∈ C)
    (fun m => (F.valid m.val m.property).gateContact o clean) (by
      intro i _ j _ diff
      apply disjoint_left.2
      intro a ha hb
      have ai : a ∈ i.val.arms := (i.val.inner_gate G) ▸ ha
      have aj : a ∈ j.val.arms := (j.val.inner_gate G) ▸ hb
      exact diff (Subtype.ext (F.private_arms i i.property j j.property a ai aj)))

theorem cluster_placement (o : Oriented G) (clean : NoGoodRun G K) (C : ArcPin.ArcSet) :
    GatePatch ((F.clusterGate o clean C).shape (supp C)) G ((supp C) ∪ (F.clusterGate o clean C).privateSites) :=
  (F.clusterGate o clean C).placement (supp C)

end MoveFamily
end Seven
