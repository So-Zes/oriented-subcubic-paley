module

public import Draft.Core.TreeRoute

@[expose] public section

/-!
# Positions and exterior neighbours along an induced tree route

The position of the next vertex is the old position plus one. Inducedness
therefore leaves precisely two possible positions for a neighbour at an
interior vertex and one at an endpoint.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {nodes : List ℕ}

private theorem consecutive_index {x y : ℕ} (nd : nodes.Nodup) (pair : [x,y] <:+: nodes) :
    nodes.idxOf y = nodes.idxOf x + 1 := by
  obtain ⟨pre, tail, eq⟩ := pair
  have form : nodes = pre ++ x :: y :: tail := by simpa [List.append_assoc] using eq.symm
  have distinct : (pre ++ x :: y :: tail).Nodup := form ▸ nd
  have xf : x ∉ pre := fun hm => distinct.disjoint hm (by simp)
  have yf : y ∉ pre := fun hm => distinct.disjoint hm (by simp)
  have xy : x ≠ y := fun eq => (List.nodup_cons.1 (List.nodup_append'.1 distinct).2.1).1 (by simp [eq])
  rw [form, List.idxOf_append_of_notMem yf, List.idxOf_append_of_notMem xf, List.idxOf_cons_ne _ xy]
  simp

/-- Every retained neighbour is one position to the left or to the right. -/
theorem TreeRoute.adjacent_index (route : TreeRoute G K nodes) {x y : ℕ}
    (hx : x ∈ nodes) (hy : y ∈ nodes) (xy : Nb G x y) :
    nodes.idxOf y = nodes.idxOf x + 1 ∨ nodes.idxOf x = nodes.idxOf y + 1 :=
  (route.chordless hx hy xy).imp (consecutive_index route.distinct) (consecutive_index route.distinct)

theorem TreeRoute.reverse (route : TreeRoute G K nodes) : TreeRoute G K nodes.reverse := by
  refine ⟨List.nodup_reverse.2 route.distinct, fun _ hm => route.inside _ (List.mem_reverse.1 hm), ?_, ?_⟩
  · apply List.isChain_reverse.2
    exact route.chain.imp (fun _ _ ar => ⟨ar.2.1, ar.1, ar.2.2.2, ar.2.2.1⟩)
  · intro u v hu hv uv
    rcases route.chordless (List.mem_reverse.1 hu) (List.mem_reverse.1 hv) uv with step | step
    · exact Or.inr (by simpa using step.reverse)
    · exact Or.inl (by simpa using step.reverse)

/-- At the first vertex the second vertex is the only neighbour in the route. -/
theorem TreeRoute.head_neighbour {x y z : ℕ} {tail : List ℕ} (route : TreeRoute G K (x :: y :: tail))
    (hz : z ∈ x :: y :: tail) (xz : Nb G x z) : z = y := by
  have xy : [x,y] <:+: (x :: y :: tail) := ⟨[], tail, rfl⟩
  have pos := consecutive_index route.distinct xy
  have one := route.adjacent_index (by simp) hz xz
  have zero : (x :: y :: tail).idxOf x = 0 := by simp
  apply (List.idxOf_inj hz).1
  omega

/-- The third neighbour at an interior vertex cannot lie on the route. -/
theorem TreeRoute.third_exterior (route : TreeRoute G K nodes) {x y z t : ℕ}
    (triple : [x,y,z] <:+: nodes) (star : Star G y x z t) : t ∉ nodes := by
  intro ht
  have xy := (show [x,y] <:+: [x,y,z] from ⟨[],[z],rfl⟩).trans triple
  have yz := (show [y,z] <:+: [x,y,z] from ⟨[x],[],rfl⟩).trans triple
  have i := consecutive_index route.distinct xy
  have j := consecutive_index route.distinct yz
  have one := route.adjacent_index (triple.subset (by simp)) ht star.nb₃
  rcases one with prev | next
  · exact star.bc.symm ((List.idxOf_inj ht).1 (by omega))
  · exact star.ac.symm ((List.idxOf_inj ht).1 (by omega))

/-- A member of the route other than its two ends is pure. -/
theorem TreeRoute.pure_or_endpoint {u v z : ℕ} {mid : List ℕ} (route : TreeRoute G K (u :: (mid ++ [v])))
    (o : Oriented G) (cubic : ∀ x ∈ supp G, deg G x = 3) (hz : z ∈ u :: (mid ++ [v])) :
    z = u ∨ z = v ∨ Pure G z := by
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
  rcases hz with eq | interior | eq
  · exact Or.inl eq
  · obtain ⟨pre, suf, split⟩ := List.append_of_mem interior
    obtain ⟨front, x, last⟩ := (List.eq_nil_or_concat' (u :: pre)).resolve_left (by simp)
    have full : u :: (mid ++ [v]) = (u :: pre) ++ z :: (suf ++ [v]) := by simp [split, List.append_assoc]
    cases ending : suf ++ [v] with
    | nil => simp at ending
    | cons y rest =>
      have triple : [x,z,y] <:+: (u :: (mid ++ [v])) :=
        ⟨front, rest, by rw [full, last, ending]; simp [List.append_assoc]⟩
      exact Or.inr (Or.inr (route.pure_middle o cubic triple))
  · exact Or.inr (Or.inl eq)

end Seven
