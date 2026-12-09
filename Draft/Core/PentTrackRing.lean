module

public import Draft.Core.TrackWires
public import Draft.Core.OppositeTemplate
public import Draft.Core.OppositeMarkSites

@[expose] public section

/-!
# Actual ring and track incidences for the opposite run and mark

The five ring stars identify its entire contribution to the cut. A route
from contact 4 to contact 1 avoiding contact 2 meets the ring only at its
two designated end contacts.
-/

namespace Seven.OppositeMarks

open AlternatingPath

variable {G : Arcs} {K : Finset ℕ} {v p : Fin 5 → ℕ} {s q r : Bool}

def rimName (v : Fin 5 → ℕ) (i : ℕ) : ℕ := v (Fin.ofNat 5 i)

def pentBoundary (p : Fin 5 → ℕ) : Axis → ℕ
  | .q => p 0
  | .r => p 3
  | .z | .h => p 2

def pentSign (s q r : Bool) : Fin 5 → Bool := ![q,true,false,r,!s]

def pentLocal (v p : Fin 5 → ℕ) (s q r : Bool) :=
  ringArcs true (rimName v) ∪ contactArcs (.pent s q r) (rimName v) (p 4) (p 1) (pentBoundary p)

theorem local_ring (i : Fin 5) : (v i,v (i+1)) ∈ pentLocal v p s q r := by
  apply Finset.mem_union_left
  fin_cases i <;> simp [ringArcs,rimName] <;>
    solve_by_elim (maxDepth := 12) only [Or.inl,Or.inr,And.intro,Eq.refl]

theorem local_spoke (i : Fin 5) : SArc (pentLocal v p s q r) (pentSign s q r i) (v i) (p i) := by
  apply mem_signedEdge.1
  apply Finset.mem_union_right
  apply Finset.mem_union_left
  fin_cases i <;> simp [pentSign,Mode.start,Mode.finish,Mode.qOut,Mode.rOut,Mode.third,pentBoundary,rimName]
  solve_by_elim (maxDepth := 10) only [Or.inl,Or.inr,Eq.refl]

theorem local_subset (cycle : DirectedPentagon G v p)
    (spokes : ∀ i, SArc G (pentSign s q r i) (v i) (p i)) : pentLocal v p s q r ⊆ G := by
  have ray (i : Fin 5) := mem_signedEdge.2 (spokes i)
  apply Finset.union_subset
  · apply Finset.union_subset
    · exact Finset.insert_subset_iff.2 ⟨cycle.forward 0,Finset.insert_subset_iff.2 ⟨cycle.forward 1,
        Finset.insert_subset_iff.2 ⟨cycle.forward 2,Finset.singleton_subset_iff.2 (cycle.forward 3)⟩⟩⟩
    · exact Finset.singleton_subset_iff.2 (cycle.forward 4)
  · apply Finset.union_subset
    · exact Finset.insert_subset_iff.2 ⟨ray 4,Finset.insert_subset_iff.2 ⟨ray 1,
        Finset.insert_subset_iff.2 ⟨ray 0,Finset.insert_subset_iff.2 ⟨ray 3,Finset.singleton_subset_iff.2 (ray 2)⟩⟩⟩⟩
    · exact Finset.empty_subset _

theorem local_star (cycle : DirectedPentagon G v p) {i : Fin 5} {z : ℕ} (near : Nb G (v i) z) :
    Nb (pentLocal v p s q r) (v i) z := by
  rcases ((cycle.star i).nb z).1 near with first | second | third
  · have prev := Nb.of_mem' (local_ring (p := p) (s := s) (q := q) (r := r) (v := v) (i+4))
    have back : i+4+1 = i := by fin_cases i <;> decide
    simpa only [first,back] using prev
  · exact second.symm ▸ Nb.of_mem (local_ring i)
  · exact third.symm ▸ (local_spoke i).nb

theorem pent_contacts {d : ℕ} {site : ℕ → ℕ} (cycle : DirectedPentagon G v p)
    (route : Seven.RouteIndex G K d site) (vsOut : ∀ i, v i ∉ K) (qOut : p 0 ∉ K) (rOut : p 3 ∉ K)
    (avoids : ∀ i ≤ d, site i ≠ p 2) (start : site 0 = p 4) (finish : site d = p 1) :
    ∀ i ≤ d, ∀ j, Nb G (site i) (v j) → (i = 0 ∧ v j = v 4) ∨ (i = d ∧ v j = v 1) := by
  intro i hi j edge
  have mem := route.inside i hi
  have owner : site i = p j := by
    rcases ((cycle.star j).nb _).1 edge.symm with other | other | eq
    · exact False.elim (vsOut _ (other ▸ mem))
    · exact False.elim (vsOut _ (other ▸ mem))
    · exact eq
  fin_cases j
  · exact False.elim (qOut (owner ▸ mem))
  · exact Or.inr ⟨route.distinct _ hi _ le_rfl (owner.trans finish.symm),rfl⟩
  · exact False.elim (avoids i hi owner)
  · exact False.elim (rOut (owner ▸ mem))
  · exact Or.inl ⟨route.distinct _ hi 0 (by omega) (owner.trans start.symm),rfl⟩

theorem pent_port_off {d : ℕ} {site port : ℕ → ℕ} (ports : RoutePorts G d site port (v 4) (v 1))
    (contacts : ∀ i ≤ d, ∀ j, Nb G (site i) (v j) → (i = 0 ∧ v j = v 4) ∨ (i = d ∧ v j = v 1)) :
    ∀ i ≤ d, ∀ j, port i ≠ v j := by
  intro i hi j eq
  have star := ports.star i hi
  rcases contacts i hi j (eq ▸ star.nb₃) with ⟨first,cap⟩ | ⟨last,cap⟩
  · apply star.ac
    simpa [prior,first] using (eq.trans cap).symm
  · apply star.bc
    simpa [after,last] using (eq.trans cap).symm

end Seven.OppositeMarks
