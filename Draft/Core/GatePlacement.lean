module

public import Draft.Core.GatePatch

@[expose] public section

/-!
# Placing a cluster gate on the original arc set

Each marked arm or paired run supplies its private vertices and their full
stars. Removing these vertices exposes the ordinary core edges and all
boundary contacts. Each exposed edge becomes a direct or a signed tip
piece according to which endpoints belong to the core.
-/

namespace Seven

open Finset

structure GateArms (G : ArcPin.ArcSet) where
  pieces : Finset GatePiece
  placed : ∀ p ∈ pieces, p.Placed
  separate : ∀ p ∈ pieces, ∀ q ∈ pieces, p ≠ q → Disjoint p.inner (supp q.arcs)
  incident : ∀ e ∈ G, ∀ p ∈ pieces, e.1 ∈ p.inner ∨ e.2 ∈ p.inner → e ∈ p.arcs

namespace GateArms

variable {G : ArcPin.ArcSet} (A : GateArms G)

def privateSites : Finset ℕ := A.pieces.biUnion GatePiece.inner

def raw (core : Finset ℕ) : ArcPin.ArcSet :=
  (del G A.privateSites).filter fun e => e.1 ∈ core ∨ e.2 ∈ core

def boundaryPiece (core : Finset ℕ) (e : ℕ × ℕ) : GatePiece :=
  if e.1 ∈ core then
    if e.2 ∈ core then .direct e.1 e.2 else .tip e.1 e.2 true
  else .tip e.2 e.1 false

def shape (core : Finset ℕ) : GateShape :=
  ⟨core,A.pieces ∪ (A.raw core).image (boundaryPiece core)⟩

private theorem boundary_single (core : Finset ℕ) (e : ℕ × ℕ) :
    (boundaryPiece core e).arcs = {e} ∧ (boundaryPiece core e).inner = ∅ ∧ (boundaryPiece core e).Placed := by
  rcases e with ⟨x,y⟩
  by_cases xIn : x ∈ core <;> by_cases yIn : y ∈ core <;>
    simp [boundaryPiece,xIn,yIn,GatePiece.arcs,GatePiece.inner,GatePiece.Placed,ArcPin.leg]

private theorem in_private {p : GatePiece} (hp : p ∈ A.pieces) : p.inner ⊆ A.privateSites :=
  fun _ hv => mem_biUnion.2 ⟨p,hp,hv⟩

theorem placement (core : Finset ℕ) : GatePatch (A.shape core) G (core ∪ A.privateSites) where
  placed := by
    intro p hp
    rcases mem_union.1 hp with arm | raw
    · exact A.placed p arm
    · obtain ⟨e,_,rfl⟩ := mem_image.1 raw
      exact (boundary_single core e).2.2
  private_parts := by
    intro p hp q hq different
    rcases mem_union.1 hp with arm | raw
    · rcases mem_union.1 hq with old | fresh
      · exact A.separate p arm q old different
      · obtain ⟨e,he,rfl⟩ := mem_image.1 fresh
        obtain ⟨_,outside,_⟩ := mem_del.1 (mem_filter.1 he).1
        have last := (mem_del.1 (mem_filter.1 he).1).2.2
        rw [(boundary_single core e).1]
        apply disjoint_left.2
        intro v inner support
        have inAll := A.in_private arm inner
        rw [supp_singleton,mem_insert,mem_singleton] at support
        exact support.elim (fun eq => outside (eq ▸ inAll)) (fun eq => last (eq ▸ inAll))
    · obtain ⟨e,_,rfl⟩ := mem_image.1 raw
      rw [(boundary_single core e).2.1]
      exact Finset.disjoint_empty_left _
  core_inside := subset_union_left
  arm_inside := by
    intro p hp
    rcases mem_union.1 hp with arm | raw
    · exact (A.in_private arm).trans subset_union_right
    · obtain ⟨e,_,rfl⟩ := mem_image.1 raw
      rw [(boundary_single core e).2.1]
      exact empty_subset _
  cover := by
    intro e he
    by_cases near : e.1 ∈ A.privateSites ∨ e.2 ∈ A.privateSites
    · rcases near with first | second
      · obtain ⟨p,hp,hv⟩ := mem_biUnion.1 first
        exact mem_union_right _ (mem_biUnion.2 ⟨p,mem_union_left _ hp,A.incident e he p hp (Or.inl hv)⟩)
      · obtain ⟨p,hp,hv⟩ := mem_biUnion.1 second
        exact mem_union_right _ (mem_biUnion.2 ⟨p,mem_union_left _ hp,A.incident e he p hp (Or.inr hv)⟩)
    obtain ⟨va,wa⟩ := not_or.1 near
    by_cases meets : e.1 ∈ core ∨ e.2 ∈ core
    · have raw : e ∈ A.raw core := mem_filter.2 ⟨mem_del.2 ⟨he,va,wa⟩,meets⟩
      refine mem_union_right _ (mem_biUnion.2 ⟨boundaryPiece core e,mem_union_right _ (mem_image_of_mem _ raw),?_⟩)
      rw [(boundary_single core e).1]
      exact mem_singleton_self _
    · obtain ⟨vc,wc⟩ := not_or.1 meets
      exact mem_union_left _ (mem_del.2 ⟨he,fun h => (mem_union.1 h).elim vc va,
        fun h => (mem_union.1 h).elim wc wa⟩)

end GateArms
end Seven
