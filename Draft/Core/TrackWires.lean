module

public import Draft.Core.IndexedPath
public import Draft.Core.RouteIndex

@[expose] public section

/-!
# The actual arcs of a track and its two end incidences

A prescribed first path edge fixes all subsequent directions when every
later site is pure. The exact stars then identify every arc incident with
the path.
-/

namespace Seven.AlternatingPath

variable {G A : Arcs} {K : Finset ℕ} {k : Kind} {site port : ℕ → ℕ} {d first last : ℕ}

theorem mem_signedEdge {s : Bool} {x y : ℕ} : signedEdge s x y ∈ A ↔ SArc A s x y := by
  cases s <;> simp [signedEdge]

/-- At a pure vertex the direction at one neighbour fixes all incidences. -/
theorem pure_direction {x y : ℕ} {s : Bool} (o : Oriented G) (pure : Pure G x)
    (edge : SArc G s x y) {z : ℕ} (xz : Nb G x z) : SArc G s x z := by
  obtain ⟨t,all⟩ := pure_iff.1 pure
  have same := edge.unique o (all y edge.nb)
  exact same.symm ▸ all z xz

/-- The two direction sequences extracted from the graph agree with the path table. -/
theorem RouteIndex.track_directions (route : Seven.RouteIndex G K d site) (o : Oriented G)
    (ports : RoutePorts G d site port first last) (pureEnd : Pure G (site d))
    (startStep : SArc G k.pathOut (site 0) (site 1)) (startPort : SArc G k.portOut (site 0) (port 0)) :
    (∀ i < d, SArc G (direction k i) (site i) (site (i+1))) ∧
      (∀ i ≤ d, SArc G (portDirection k i) (site i) (port i)) ∧
      (∀ i ≤ d, 0 < i → ∀ z, Nb G (site i) z → SArc G (direction k i) (site i) z) := by
  have pureAt {i : ℕ} (bound : i ≤ d) (pos : 0 < i) : Pure G (site i) := by
    by_cases eq : i = d
    · exact eq.symm ▸ pureEnd
    · exact route.internal i (by omega) pos
  have path (i : ℕ) (hi : i < d) : SArc G (direction k i) (site i) (site (i+1)) := by
    induction i with
    | zero => exact startStep
    | succ j ih => exact pure_direction o (pureAt (by omega) (by omega)) (ih (by omega)).symm (route.next _ hi)
  have outward (i : ℕ) (hi : i ≤ d) (pos : 0 < i) (z : ℕ) (edge : Nb G (site i) z) :
      SArc G (direction k i) (site i) z := by
    cases i with
    | zero => omega
    | succ j => exact pure_direction o (pureAt hi pos) (path j (by omega)).symm edge
  refine ⟨path,?_,outward⟩
  intro i hi
  cases i with
  | zero => exact startPort
  | succ j => exact outward (j+1) hi (by omega) _ (ports.star _ hi).nb₃

theorem wires_subset (path : ∀ i < d, SArc G (direction k i) (site i) (site (i+1)))
    (ports : ∀ i ≤ d, SArc G (portDirection k i) (site i) (port i)) : wires k site port d ⊆ G := by
  induction d with
  | zero => exact Finset.singleton_subset_iff.2 (mem_signedEdge.2 (ports 0 le_rfl))
  | succ d ih =>
    apply Finset.insert_subset_iff.2 ⟨mem_signedEdge.2 (path d (by omega)),?_⟩
    apply Finset.insert_subset_iff.2 ⟨mem_signedEdge.2 (ports (d+1) le_rfl),?_⟩
    exact ih (fun i hi => path i (by omega)) (fun i hi => ports i (by omega))

/-- The model graph covering the wires and the two end contacts contains
all undirected incidences at each path vertex. -/
theorem cover_path_stars (ports : RoutePorts G d site port first last) (hit : wires k site port d ⊆ A)
    (startCap : Nb A (site 0) first) (endCap : Nb A (site d) last) (i : ℕ) (hi : i ≤ d)
    {z : ℕ} (edge : Nb G (site i) z) : Nb A (site i) z := by
  rcases ((ports.star _ hi).nb z).1 edge with rfl | rfl | rfl
  · by_cases atStart : i = 0
    · simpa [prior,atStart] using startCap
    · have prev := (mem_signedEdge.1 (hit (path_wire k site port (i := i-1) (by omega)))).nb.symm
      simpa [prior,atStart,show i-1+1=i by omega] using prev
  · by_cases atEnd : i = d
    · simpa [after,atEnd] using endCap
    · simpa [after,atEnd] using (mem_signedEdge.1 (hit (path_wire k site port (i := i) (by omega)))).nb
  · exact (mem_signedEdge.1 (hit (port_wire k site port hi))).nb

/-- Adjacency coverage of all the cut vertices gives coverage of directed arcs. -/
theorem cover_from_stars (o : Oriented G) (inside : A ⊆ G) {X : Finset ℕ}
    (cover : ∀ x ∈ X, ∀ z, Nb G x z → Nb A x z) : G ⊆ del G X ∪ A := by
  intro e he
  by_cases fst : e.1 ∈ X
  · have nb := cover _ fst _ (Nb.of_mem he)
    rcases nb with yes | no
    · exact Finset.mem_union_right _ yes
    · exact False.elim (o _ _ he (inside no))
  by_cases snd : e.2 ∈ X
  · have nb := cover _ snd _ (Nb.of_mem' he)
    rcases nb with no | yes
    · exact False.elim (o _ _ he (inside no))
    · exact Finset.mem_union_right _ yes
  · exact Finset.mem_union_left _ (mem_del.2 ⟨he,fst,snd⟩)

end Seven.AlternatingPath
