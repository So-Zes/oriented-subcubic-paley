module

public import Draft.Core.GatePlacement

@[expose] public section

/-!
# Combining marked arms and paired runs into one gate

A contact has a private set within the visible arms. The only visible arms
on any of its edges are its own private vertices. Thus disjoint private
sets suffice to assemble arbitrary finite selections of both kinds.
-/

namespace Seven

open Finset

structure GateContact (G : ArcPin.ArcSet) (visible : Finset ℕ) where
  piece : GatePiece
  placed : piece.Placed
  inside : piece.inner ⊆ visible
  arms_only : ∀ a ∈ visible, a ∈ supp piece.arcs → a ∈ piece.inner
  incident : ∀ e ∈ G, e.1 ∈ piece.inner ∨ e.2 ∈ piece.inner → e ∈ piece.arcs

namespace GateContact

variable {G : ArcPin.ArcSet} {visible : Finset ℕ}

/-- Assemble exactly the selected marks and runs. -/
def assemble {ι : Type*} (L : Finset ι) (pieces : ι → GateContact G visible)
    (apart : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (pieces i).piece.inner (pieces j).piece.inner) :
    GateArms G where
  pieces := L.image fun i => (pieces i).piece
  placed := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.1 hp
    exact (pieces i).placed
  separate := by
    intro p hp q hq diff
    obtain ⟨i,hi,rfl⟩ := mem_image.1 hp
    obtain ⟨j,hj,rfl⟩ := mem_image.1 hq
    have ne : i ≠ j := fun eq => diff (eq ▸ rfl)
    exact disjoint_left.2 fun a ha hb => disjoint_left.1 (apart i hi j hj ne) ha
      ((pieces j).arms_only a ((pieces i).inside ha) hb)
  incident := by
    intro e he p hp used
    obtain ⟨i,_,rfl⟩ := mem_image.1 hp
    exact (pieces i).incident e he used

end GateContact
end Seven
