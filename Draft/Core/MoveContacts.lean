module

public import Draft.Core.LegMove
public import Draft.Core.WordArm

@[expose] public section

/-!
# The exact residual mark of a physical pin or run conversion

An unchanged ordinary move marks its own arm. A converted run marks the
other arm, with the retained arm as one of its two exterior ports. This
records its actual owner, directed two-edge path and surviving reverse
arc in H″.
-/

namespace Seven

open Finset

structure MarkNames where
  owner : ℕ
  left : ℕ
  arm : ℕ
  right : ℕ
  deriving DecidableEq

namespace MarkNames

def reverse (c : MarkNames) := (c.right,c.left)

structure Realised (c : MarkNames) (G : ArcPin.ArcSet) : Prop where
  star : Star G c.arm c.owner c.left c.right
  incoming : (c.left,c.arm) ∈ G
  outgoing : (c.arm,c.right) ∈ G

end MarkNames

namespace LegMove

def residual (m : LegMove) : Option Bool → Option MarkNames
  | none => if m.first = m.last then some ⟨m.firstSite,m.left,m.first,m.right⟩ else none
  | some s => if m.first = m.last then none else if s then some ⟨m.lastSite,m.first,m.last,m.right⟩
              else some ⟨m.firstSite,m.left,m.first,m.last⟩

def shore (m : LegMove) : Option Bool → ArcPin.ArcSet
  | none => {m.old}
  | some s => (m.pin s).arcs

/-- All fields needed for the residual mark in either mode. -/
theorem Valid.residual {m : LegMove} {G : ArcPin.ArcSet} {K X : Finset ℕ}
    (move : m.Valid G K X) (o : Oriented G) {mode : Option Bool} {c : MarkNames}
    (hit : m.residual mode = some c) :
    c.Realised G ∧ c.arm ∈ m.arms ∧ c.arm ∉ K ∧ (c.owner = m.firstSite ∨ c.owner = m.lastSite) ∧
      c.reverse ∈ m.shore mode ∧ ∀ s, mode = some s → c.arm ≠ (m.pin s).middle := by
  rcases move.shape with ⟨eq,_,_,out,star⟩ | ⟨run,left,right⟩
  · cases mode with
    | none =>
      simp only [LegMove.residual,ite_eq_left eq,Option.some.injEq] at hit
      subst c
      exact ⟨⟨star,move.incoming,eq.symm ▸ move.outgoing⟩,mem_insert_self ..,out,Or.inl rfl,
        mem_singleton_self _,fun _ h => nomatch h⟩
    | some s => simp [LegMove.residual,eq] at hit
  · have ne := o.ne run.middle
    cases mode with
    | none => simp [LegMove.residual,ne] at hit
    | some s =>
      cases s with
      | false =>
        simp only [LegMove.residual,ite_eq_right ne,Bool.false_eq_true,ite_false,Option.some.injEq] at hit
        subst c
        refine ⟨⟨left.swap,move.incoming,run.middle⟩,mem_insert_self ..,run.leftOut,Or.inl rfl,?_,?_⟩
        · simp [MarkNames.reverse,shore,pin,ne,ArcPin.arcs,ArcPin.leg]
        · intro t ht
          cases ht
          simp [pin,ne]
      | true =>
        simp only [LegMove.residual,ite_eq_right ne,ite_true,Option.some.injEq] at hit
        subst c
        refine ⟨⟨right,run.middle,move.outgoing⟩,mem_insert_of_mem (mem_singleton_self _),
          run.rightOut,Or.inr rfl,?_,?_⟩
        · simp [MarkNames.reverse,shore,pin,ne,ArcPin.arcs,ArcPin.leg]
        · intro t ht
          cases ht
          simpa [pin,ne] using ne.symm

end LegMove
end Seven
