module

public import Draft.Core.MoveMarks
public import Draft.Core.KeptMoveEdges
public import Draft.Core.OpenExtraction

@[expose] public section

/-!
# The open path word of a full or truncated move catalogue

The remaining variables are exactly the deleted arms which were neither
eliminated as ordinary marks nor retained by a pin. Their links and all
path contacts are read from the original graph. The only boundary
conditions in the extracted word are physical shore arcs of the moves.
-/

namespace Seven.MoveFamily.Choices

open Finset PathWord

variable {G : ArcPin.ArcSet} {K V A : Finset ℕ} {T : MoveCatalog G K V A} {ps : List ArcPin}
    (C : T.family.Choices ps)

def openVariables := A \ (C.arms ∪ middles ps)

def conditions := T.family.moves.biUnion fun m => m.shore (C.mode m)

theorem boundary_conditions : C.conditions ⊆ ArcPin.expandAll ps T.family.graph := by
  intro e he
  obtain ⟨m,hm,edge⟩ := mem_biUnion.1 he
  exact C.retained hm edge

theorem variables_free : Disjoint (supp (ArcPin.expandAll ps T.family.graph)) C.openVariables := by
  apply disjoint_left.2
  intro z inH var
  obtain ⟨inA,omitted⟩ := mem_sdiff.1 var
  rcases mem_union.1 (C.support inH) with old | kept
  · exact (mem_sdiff.1 (T.family.support old)).2 (mem_union_right _ inA)
  · exact omitted (mem_union_right _ kept)

include C in
private theorem original {e : ℕ × ℕ} (girth : Girth5 G) (edge : e ∈ del G (V ∪ A)) :
    e ∈ ArcPin.expandAll ps T.family.graph := by
  rw [ArcPin.expandAll_eq ps C.independent C.keys]
  refine mem_union_left _ (mem_sdiff.2 ⟨mem_union_left _ edge,?_⟩)
  intro gone
  obtain ⟨p,hp,eq⟩ := ArcPin.mem_oldArcs.1 gone
  obtain ⟨m,hm,s,_,rfl⟩ := C.all p hp
  have same : m.old = e := (m.pin_old s).symm.trans eq
  have touches : m.old ∈ G := by
    rw [same]
    exact del_subset edge
  exact (T.family.valid _ hm).remote girth (Nb.of_mem' touches)

theorem exterior (girth : Girth5 G) (o : Oriented G) :
    del G ((V ∪ C.arms) ∪ C.openVariables) ⊆ ArcPin.expandAll ps T.family.graph := by
  intro e he
  obtain ⟨arc,first,last⟩ := mem_del.1 he
  have facts {v : ℕ} (outside : v ∉ (V ∪ C.arms) ∪ C.openVariables) :
      v ∉ V ∧ v ∉ C.arms ∧ (v ∈ A → v ∈ middles ps) := by
    have vs : v ∉ V := fun h => outside (mem_union_left _ (mem_union_left _ h))
    have va : v ∉ C.arms := fun h => outside (mem_union_left _ (mem_union_right _ h))
    refine ⟨vs,va,fun inA => ?_⟩
    by_contra lost
    exact outside (mem_union_right _ (mem_sdiff.2 ⟨inA,fun h => (mem_union.1 h).elim va lost⟩))
  obtain ⟨v₁,a₁,m₁⟩ := facts first
  obtain ⟨v₂,a₂,m₂⟩ := facts last
  by_cases touch : e.1 ∈ A ∨ e.2 ∈ A
  · have pinned : ∃ p ∈ ps, e.1 = p.middle ∨ e.2 = p.middle := by
      rcases touch with firstA | lastA
      · obtain ⟨p,hp,eq⟩ := mem_image.1 (m₁ firstA)
        exact ⟨p,List.mem_toFinset.1 hp,Or.inl eq.symm⟩
      · obtain ⟨p,hp,eq⟩ := mem_image.1 (m₂ lastA)
        exact ⟨p,List.mem_toFinset.1 hp,Or.inr eq.symm⟩
    obtain ⟨p,hp,hit⟩ := pinned
    obtain ⟨m,hm,s,mode,rfl⟩ := C.all p hp
    have remote {v : ℕ} (hv : v ∈ V) : e.1 ≠ v ∧ e.2 ≠ v :=
      ⟨fun eq => v₁ (eq.symm ▸ hv), fun eq => v₂ (eq.symm ▸ hv)⟩
    have legs := (T.family.valid m hm).pinned_edge o s arc hit (remote (T.names m hm).2.1)
      (remote (T.names m hm).2.2) (fun c hc => by
        have used : c ∈ C.marks := C.mem_marks.2 ⟨m,hm,mode.symm ▸ hc⟩
        have mem : c.arm ∈ C.arms := mem_image_of_mem _ used
        exact ⟨fun eq => a₁ (eq.symm ▸ mem),fun eq => a₂ (eq.symm ▸ mem)⟩)
    rw [ArcPin.expandAll_eq ps C.independent C.keys]
    exact mem_union_right _ (ArcPin.mem_newArcs.2 ⟨m.pin s,hp,legs⟩)
  · obtain ⟨q,r⟩ := not_or.1 touch
    exact C.original girth (mem_del.2 ⟨arc,fun h => (mem_union.1 h).elim v₁ q,fun h => (mem_union.1 h).elim v₂ r⟩)

/-- The word on the chosen path with all its actual residual, open, and
fixed incidences; no further geometric coverage fields are required. -/
noncomputable def word (zone : ArmZone G K V A) (o : Oriented G) (xs : List ℕ) (last : ℕ) : OpenWord :=
  (C.marked zone o).physicalWord (signedPath G last xs) last C.openVariables C.conditions

theorem «extends» {xs : List ℕ} {last : ℕ} (zone : ArmZone G K V A) (o : Oriented G) (girth : Girth5 G)
    (route : TreeRoute G K (xs ++ [last])) (sites : (xs ++ [last]).toFinset = V)
    (tables : (C.word zone o xs last).FrontCertificate)
    {f : ℕ → Colour} (hf : QMap (ArcPin.expandAll ps T.family.graph) f) :
    ∃ g, QMap G g ∧ ∀ v ∈ supp (ArcPin.expandAll ps T.family.graph), g v = f v :=
  (C.marked zone o).physical_extension route sites o C.boundary_conditions C.variables_free (C.exterior girth o) tables hf

end Seven.MoveFamily.Choices
