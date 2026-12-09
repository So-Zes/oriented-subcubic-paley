module

public import Draft.Core.PentTrackRing
public import Draft.Core.OppositeDrawing

@[expose] public section

/-!
# Building the pentagon layout from the actual route

The two pure endpoints fix the signs in the path recurrence. Every arc
meeting the deleted set lies either in the path wires, in the directed
pentagon, or in one of its five contact arcs.
-/

namespace Seven.OppositeMarks

open AlternatingPath CleanWindow

variable {G : Arcs} {K : Finset ℕ} {v p : Fin 5 → ℕ} {site port : ℕ → ℕ} {d : ℕ} {s q r : Bool}

def pentKind (s : Bool) := if s then Kind.source else Kind.sink

theorem pentKind_directions : (pentKind s).portOut = s ∧ (pentKind s).pathOut = s := by
  cases s <;> decide +kernel

theorem pent_admissible : Admissible (.pent s q r) (pentKind s) := by
  cases s
  · exact .pentSink _ _
  · exact .pentSource _ _

/-- The data extracted from the tree and five ring stars, before applying the colour table. -/
structure PentTrack (G : Arcs) (K : Finset ℕ) (v p : Fin 5 → ℕ) (d : ℕ) (site port : ℕ → ℕ)
    (s q r : Bool) : Prop where
  cycle : DirectedPentagon G v p
  route : Seven.RouteIndex G K d site
  ports : RoutePorts G d site port (v 4) (v 1)
  first : site 0 = p 4
  finalSite : site d = p 1
  long : 2 ≤ d
  noRim : ∀ i, v i ∉ K
  noQ : p 0 ∉ K
  noR : p 3 ∉ K
  noZ : ∀ i ≤ d, site i ≠ p 2
  sourcePure : Pure G (p 4)
  sinkPure : Pure G (p 1)
  spokes : ∀ i, SArc G (pentSign s q r i) (v i) (p i)

theorem PentTrack.signs (T : PentTrack G K v p d site port s q r) (o : Oriented G) :
    direction (pentKind s) d = false ∧ wires (pentKind s) site port d ⊆ G := by
  have start : SArc G s (site 0) (v 4) := by
    have edge : SArc G (!s) (v 4) (p 4) := T.spokes 4
    simpa only [T.first,Bool.not_not] using edge.symm
  have at_start {z : ℕ} (h : Nb G (site 0) z) := pure_direction o (T.first.symm ▸ T.sourcePure) start h
  have step := at_start (T.route.next 0 (by have := T.long; omega))
  have portStep := at_start (T.ports.star 0 (by omega)).nb₃
  rw [← (@pentKind_directions s).2] at step
  rw [← (@pentKind_directions s).1] at portStep
  obtain ⟨forward,ext,signs⟩ := AlternatingPath.RouteIndex.track_directions T.route o T.ports
    (T.finalSite.symm ▸ T.sinkPure) step portStep
  have ending : SArc G false (site d) (v 1) := by
    rw [T.finalSite]
    exact (show SArc G true (v 1) (p 1) from T.spokes 1).symm
  exact ⟨(signs d le_rfl (by have := T.long; omega) _ ending.nb).unique o ending,wires_subset forward ext⟩

/-- Turn the extracted pentagon and its track into the finite-colour template. -/
def PentTrack.layout (T : PentTrack G K v p d site port s q r) (o : Oriented G) (girth : Girth5 G) :
    Layout (.pent s q r) (pentKind s) G := by
  have flow := T.signs o
  have touch := pent_contacts T.cycle T.route T.noRim T.noQ T.noR T.noZ T.first T.finalSite
  have removed (i : ℕ) (hi : i ≤ d) : site i ∉ rimSet (.pent s q r) (rimName v) := by
    intro h
    obtain ⟨j,_,eq⟩ := mem_rimSet.1 h
    exact T.noRim _ (eq.symm ▸ T.route.inside _ hi)
  have portOff := pent_port_off T.ports touch
  have no (j : Fin 5) : p j ∉ rimSet (.pent s q r) (rimName v) := by
    rintro hj
    obtain ⟨i,_,eq⟩ := mem_rimSet.1 hj
    exact T.cycle.outside girth _ _ eq.symm
  refine {
    d := d
    site := site
    port := port
    rim := rimName v
    boundary := pentBoundary p
    long := T.long
    finalSign := flow.1
    distinct := T.route.distinct
    offPath := T.ports.outside
    rimDistinct := ?_
    rimOffPath := ?_
    boundaryOff := ?_
    cover := ?_ }
  · intro i hi j hj eq
    change i < 5 at hi
    change j < 5 at hj
    have indices := congrArg Fin.val (T.cycle.injective eq)
    simpa [Fin.ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using indices
  · intro i hi
    refine ⟨removed _ hi,?_⟩
    intro bad
    obtain ⟨j,_,eq⟩ := mem_rimSet.1 bad
    exact portOff i hi _ eq.symm
  · intro a
    have off (j : Fin 5) (ok : ∀ i ≤ d, site i ≠ p j) : p j ∉ sites site d := by
      rintro bad
      obtain ⟨i,hi,hit⟩ := mem_sites.1 bad
      exact ok i hi hit
    cases a
    · exact ⟨no 0,off 0 (fun i hi eq => T.noQ (eq ▸ T.route.inside i hi))⟩
    · exact ⟨no 3,off 3 (fun i hi eq => T.noR (eq ▸ T.route.inside i hi))⟩
    · exact ⟨no 2,off 2 T.noZ⟩
    · exact ⟨no 2,off 2 T.noZ⟩
  · let W := wires (pentKind s) site port d ∪ pentLocal v p s q r
    have sub : W ⊆ G := Finset.union_subset flow.2 (local_subset T.cycle T.spokes)
    have cap (j : Fin 5) : Nb W (p j) (v j) := (local_spoke (s := s) (q := q) (r := r) j).nb.symm.mono
      (B := W) Finset.subset_union_right
    have cover := cover_from_stars o sub (X := rimSet (.pent s q r) (rimName v) ∪ sites site d) (by
      intro x hx z edge
      rcases Finset.mem_union.1 hx with hr | hp
      · obtain ⟨j,_,eq⟩ := mem_rimSet.1 hr
        subst x
        exact (local_star T.cycle edge).mono Finset.subset_union_right
      · obtain ⟨i,bound,eq⟩ := mem_sites.1 hp
        subst x
        exact cover_path_stars T.ports (k := pentKind s) Finset.subset_union_left
          (T.first.symm ▸ cap 4) (T.finalSite.symm ▸ cap 1) i bound edge)
    simpa only [T.first,T.finalSite,W,pentLocal,Mode.pentagon,Finset.union_assoc] using cover

end Seven.OppositeMarks
