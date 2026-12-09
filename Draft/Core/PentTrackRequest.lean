module

public import Draft.Core.PentTrackLayout

@[expose] public section

/-!
# Obtaining each pentagon request on the true exterior

The three possible exterior vertices are pairwise distinct and independent.
Whichever row of the table applies, its single directed request is available
on the smaller graph. A translation then normalizes the first path port.
-/

namespace Seven.OppositeMarks

open CleanWindow AlternatingPath

variable {G : Arcs} {K : Finset ℕ} {v p : Fin 5 → ℕ} {site port : ℕ → ℕ} {d n : ℕ} {s q r : Bool}

def pair (s q r : Bool) : Fin 5 × Fin 5 :=
  if !q && r then (if s then (2,0) else (3,2)) else if q && !r then (3,0) else (0,3)

private theorem pair_indices : ∀ s q r, let ij := pair s q r
    ij.1 ≠ ij.2 ∧ (ij.1 = 0 ∨ ij.1 = 2 ∨ ij.1 = 3) ∧ (ij.2 = 0 ∨ ij.2 = 2 ∨ ij.2 = 3) := by
  decide +kernel

private theorem table_request (f : ℕ → Colour) (t : Colour)
    (edge : paley (f (p (pair s q r).1)) (f (p (pair s q r).2))) :
    Request (.pent s q r) t (addr (f (p 0)) (f (p 3)) (f (p 2)) (f (p 2))) := by
  obtain ⟨c₀,c₃,c₂,_⟩ := coords (f (p 0)) (f (p 3)) (f (p 2)) (f (p 2))
  cases s <;> cases q <;> cases r <;> simp only [Request,ite_true,Bool.false_eq_true,ite_false,c₀,c₃,c₂] <;> exact edge

theorem PentTrack.maps (T : PentTrack G K v p d site port s q r) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G) (sep : NoSharedPentagon G) : Maps G := by
  let L := T.layout failure.graph.oriented girth
  let X := rimSet (.pent s q r) (rimName v) ∪ sites site d
  have rim (i : Fin 5) : v i ∈ X := by
    apply Finset.mem_union_left
    apply (mem_rimSet (m := .pent s q r) (r := rimName v)).2 ⟨i.val,i.isLt,?_⟩
    exact congrArg v (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have support : X ⊆ supp G := by
    intro x hx
    rcases Finset.mem_union.1 hx with hr | hp
    · obtain ⟨i,_,eq⟩ := mem_rimSet.1 hr
      exact eq ▸ (T.cycle.star (Fin.ofNat 5 i)).mem_supp
    · obtain ⟨i,hi,eq⟩ := mem_sites.1 hp
      exact eq ▸ (T.ports.star i hi).mem_supp
  have out (a : Axis) : pentBoundary p a ∉ X :=
    Finset.notMem_union.2 ⟨(L.boundaryOff a).1,(L.boundaryOff a).2⟩
  have outer (i : Fin 5) (ok : i = 0 ∨ i = 2 ∨ i = 3) : OuterAt G X (p i) := by
    refine ⟨?_,v i,rim i,(T.cycle.star i).nb₃.symm⟩
    rcases ok with rfl | rfl | rfl
    · exact out .q
    · exact out .z
    · exact out .r
  have indices := pair_indices s q r
  obtain ⟨ne,far⟩ := T.cycle.separate girth sep indices.1
  obtain ⟨f,hf,request⟩ := failure.one_arc theoremS ends girth ⟨_,rim 0⟩ support
    (outer _ indices.2.1) (outer _ indices.2.2) ne (fun e => far (Nb.of_mem' e))
  obtain ⟨σ,aut,zero⟩ := exists_aut_label (f (port 0)) 0
  apply L.maps pent_admissible (hf.aut aut) zero
  exact table_request (σ ∘ f) _ (aut _ _ request)

end Seven.OppositeMarks
