module

public import Draft.Core.TreeExtension

@[expose] public section

/-!
# Indexing a simple induced route and recovering its three incidences

The two endpoints have a specified neighbour outside the route. At each site
there is one further port, which may coincide with another port but cannot
be a route vertex.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {d : ℕ} {site : ℕ → ℕ}

/-- A chordless route presented by the consecutive indices from zero to `d`. -/
structure RouteIndex (G : Finset (ℕ × ℕ)) (K : Finset ℕ) (d : ℕ) (site : ℕ → ℕ) : Prop where
  inside : ∀ i ≤ d, site i ∈ K
  distinct : ∀ i ≤ d, ∀ j ≤ d, site i = site j → i = j
  next : ∀ i < d, Nb G (site i) (site (i+1))
  adjacent : ∀ i ≤ d, ∀ j ≤ d, Nb G (site i) (site j) → i = j+1 ∨ j = i+1
  internal : ∀ i < d, 0 < i → Pure G (site i)

def routeEntry (nodes : List ℕ) (i : ℕ) : ℕ := nodes[i]!

/-- Every tree route yields an indexed route with exactly the same sites. -/
theorem TreeRoute.index {u v : ℕ} {mid : List ℕ} (route : TreeRoute G K (u :: (mid ++ [v])))
    (o : Oriented G) (cubic : ∀ z ∈ supp G, deg G z = 3) :
    let nodes := u :: (mid ++ [v])
    let d := mid.length + 1
    RouteIndex G K d (routeEntry nodes) ∧ routeEntry nodes 0 = u ∧ routeEntry nodes d = v ∧
      ∀ i ≤ d, routeEntry nodes i ∈ nodes := by
  let nodes := u :: (mid ++ [v])
  let d := mid.length + 1
  have size : nodes.length = d+1 := by simp [nodes,d]
  have ix {i : ℕ} (bound : i ≤ d) : routeEntry nodes i = nodes[i]'(by omega) :=
    getElem!_pos _ _ (by omega)
  have member (i : ℕ) (bound : i ≤ d) : routeEntry nodes i ∈ nodes := (ix bound).symm ▸ List.getElem_mem _
  have pos (i : ℕ) (bound : i ≤ d) : nodes.idxOf (routeEntry nodes i) = i := by
    rw [ix bound]
    exact route.distinct.idxOf_getElem _ _
  have inj (i : ℕ) (hi : i ≤ d) (j : ℕ) (hj : j ≤ d) (eq : routeEntry nodes i = routeEntry nodes j) : i = j :=
    (pos _ hi).symm.trans ((congrArg nodes.idxOf eq).trans (pos _ hj))
  have start : routeEntry nodes 0 = u := rfl
  have finish : routeEntry nodes d = v := by
    rw [ix le_rfl]
    change (mid ++ [v])[mid.length] = v
    simp
  refine ⟨⟨fun i bound => route.inside _ (member i bound),inj,?_,?_,?_⟩,start,finish,member⟩
  · intro i hi
    rw [ix (by omega : i ≤ d),ix (by omega : i+1 ≤ d)]
    exact (List.isChain_iff_getElem.1 route.chain i (show i+1 < nodes.length by omega)).2.2.1.nb
  · intro i hi j hj edge
    have h := route.adjacent_index (member i hi) (member j hj) edge
    rw [pos i hi,pos j hj] at h
    exact h.symm
  · intro i hi positive
    rcases route.pure_or_endpoint o cubic (member i (by omega)) with first | last | inner
    · have bad := inj i (by omega) 0 (by omega) (first.trans start.symm)
      omega
    · have bad := inj i (by omega) d le_rfl (last.trans finish.symm)
      omega
    · exact inner

def prior (first : ℕ) (site : ℕ → ℕ) (i : ℕ) := if i = 0 then first else site (i-1)

def after (last : ℕ) (site : ℕ → ℕ) (d i : ℕ) := if i = d then last else site (i+1)

/-- The exact ambient stars of an indexed route. -/
structure RoutePorts (G : Finset (ℕ × ℕ)) (d : ℕ) (site port : ℕ → ℕ) (first last : ℕ) : Prop where
  star : ∀ i ≤ d, Star G (site i) (prior first site i) (after last site d i) (port i)
  outside : ∀ i ≤ d, ∀ j ≤ d, port i ≠ site j

theorem RouteIndex.ports (route : RouteIndex G K d site) (o : Oriented G) (cubic : ∀ z ∈ supp G, deg G z = 3)
    (positive : 0 < d) {first last : ℕ} (firstOut : first ∉ K) (lastOut : last ∉ K)
    (atFirst : Nb G (site 0) first) (atLast : Nb G (site d) last) :
    ∃ port, RoutePorts G d site port first last := by
  classical
  have one (i : ℕ) (hi : i ≤ d) : ∃ t, Star G (site i) (prior first site i) (after last site d i) t := by
    have left : Nb G (site i) (prior first site i) := by
      by_cases eq : i = 0
      · simpa [prior,eq] using atFirst
      · have nx := (route.next (i-1) (by omega)).symm
        simpa [prior,eq,show i-1+1=i by omega] using nx
    have right : Nb G (site i) (after last site d i) := by
      by_cases eq : i = d
      · simpa [after,eq] using atLast
      · simpa [after,eq] using route.next i (by omega)
    apply exists_star₂ o (cubic _ left.left_mem) left right
    by_cases start : i = 0
    · simpa [prior,after,start,show 0 ≠ d by omega] using
        (fun eq : first = site (0+1) => firstOut (eq.symm ▸ route.inside _ (by omega)))
    · by_cases endeq : i = d
      · simpa [prior,after,start,endeq,show d ≠ 0 by omega] using
          (fun eq : site (d-1) = last => lastOut (eq ▸ route.inside _ (by omega)))
      · simp only [prior,after,ite_eq_right start,ite_eq_right endeq]
        intro eq
        have bad := route.distinct (i-1) (by omega) (i+1) (by omega) eq
        omega
  let port := fun i => if h : i ≤ d then Classical.choose (one i h) else 0
  have stars (i : ℕ) (hi : i ≤ d) : Star G (site i) (prior first site i) (after last site d i) (port i) := by
    simpa [port,hi] using Classical.choose_spec (one i hi)
  refine ⟨port,stars,?_⟩
  intro i hi j hj eq
  have star := stars i hi
  rcases route.adjacent i hi j hj (eq ▸ star.nb₃) with left | right
  · have bad : prior first site i = site j := by simp [prior,show i ≠ 0 by omega,show i-1=j by omega]
    exact star.ac (bad.trans eq.symm)
  · have bad : after last site d i = site j := by simp [after,show i ≠ d by omega,right]
    exact star.bc (bad.trans eq.symm)

end Seven
