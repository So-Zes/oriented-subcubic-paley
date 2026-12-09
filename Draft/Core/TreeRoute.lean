module

public import Draft.Core.TreeArms

@[expose] public section

/-!
# The induced route between two vertices of a closed tree

A chord of a simple tree route would close a simple blocking cycle. Every
interior vertex has two distinct blocked neighbours and is therefore pure.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {nodes : List ℕ}

/-- A simple route of double blocking arcs, induced in the ambient graph. -/
structure TreeRoute (G : Finset (ℕ × ℕ)) (K : Finset ℕ) (nodes : List ℕ) : Prop where
  distinct : nodes.Nodup
  inside : ∀ x ∈ nodes, x ∈ K
  chain : nodes.IsChain (Within K fun u v => Blocks G u v ∧ Blocks G v u)
  chordless : ∀ ⦃u v⦄, u ∈ nodes → v ∈ nodes → Nb G u v → [u,v] <:+: nodes ∨ [v,u] <:+: nodes

/-- Two specified distinct members split a list into the initial, middle and
final sections, with either relative order possible. -/
private theorem split_pair {l : List ℕ} {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    ∃ a b c : List ℕ, l = a ++ x :: (b ++ y :: c) ∨ l = a ++ y :: (b ++ x :: c) := by
  obtain ⟨pre, post, split⟩ := List.append_of_mem hx
  rw [split, List.mem_append, List.mem_cons] at hy
  rcases hy with first | eq | last
  · obtain ⟨a, b, before⟩ := List.append_of_mem first
    exact ⟨a, b, post, Or.inr (by simp [split, before, List.append_assoc])⟩
  · exact False.elim (ne eq.symm)
  · obtain ⟨b, c, after⟩ := List.append_of_mem last
    exact ⟨pre, b, c, Or.inl (by rw [split, after])⟩

private theorem no_middle (tree : ClosedBlockingTree G K) (nd : nodes.Nodup)
    (chain : nodes.IsChain (Within K (Blocks G))) {x y : ℕ} (close : Within K (Blocks G) y x)
    {pre mid suf : List ℕ} (split : nodes = pre ++ x :: (mid ++ y :: suf)) : [x,y] <:+: nodes := by
  cases mid with
  | nil => exact ⟨pre, suf, by simp [split]⟩
  | cons z rest =>
    have segment : (x :: z :: (rest ++ [y])) <:+: nodes := ⟨pre, suf, by simp [split, List.append_assoc]⟩
    have simple := nd.sublist segment.sublist
    have forward := chain.infix segment
    have round : ((x :: z :: rest) ++ [y,x]).IsChain (Within K (Blocks G)) :=
      List.isChain_append_cons_cons.2 ⟨by simpa only [List.cons_append] using forward, close, by simp⟩
    apply False.elim
    cases rest with
    | nil => exact tree.acyclic (rest := []) simple round
    | cons t ts =>
      apply tree.acyclic (p := x) (a := z) (x := t) (rest := ts ++ [y]) simple
      simpa only [List.cons_append, List.append_assoc, List.nil_append] using round

/-- Any simple chain in the induced blocking tree is an induced route. -/
theorem TreeRoute.of_chain (tree : ClosedBlockingTree G K) (o : Oriented G)
    (induced : ∀ {u v}, u ∈ K → v ∈ K → Nb G u v → Blocks G u v ∧ Blocks G v u)
    (nd : nodes.Nodup) (members : ∀ x ∈ nodes, x ∈ K)
    (chain : nodes.IsChain (Within K fun u v => Blocks G u v ∧ Blocks G v u)) :
    TreeRoute G K nodes := by
  refine ⟨nd, members, chain, ?_⟩
  intro x y hx hy nb
  have both := induced (members _ hx) (members _ hy) nb
  have forward : nodes.IsChain (Within K (Blocks G)) :=
    chain.imp (fun _ _ ar => ⟨ar.1, ar.2.1, ar.2.2.1⟩)
  obtain ⟨pre, between, last, h | h⟩ := split_pair hx hy (o.ne_of_nb nb)
  · exact Or.inl (no_middle tree nd forward ⟨members _ hy, members _ hx, both.2⟩ h)
  · exact Or.inr (no_middle tree nd forward ⟨members _ hx, members _ hy, both.1⟩ h)

/-- The subtree of double blocking arcs gives a chordless ambient path at
arbitrary specified ends of a closed tree with at least three vertices. -/
theorem CoreFailure.tree_route {n u v : ℕ} (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (tree : ClosedBlockingTree G K) (large : 3 ≤ K.card) (hu : u ∈ K) (hv : v ∈ K) (uv : u ≠ v) :
    ∃ mid, TreeRoute G K (u :: (mid ++ [v])) := by
  obtain ⟨l, nd, chain, start, finish⟩ := simple_chain_of_reachable (tree.connected hu hv)
  obtain ⟨front, split⟩ := List.getLast?_eq_some_iff.1 finish
  cases front with
  | nil => exact False.elim (uv (by simpa [split] using start.symm))
  | cons a mid =>
    have eq : a = u := by simpa [split] using start
    subst a
    rw [split] at nd chain
    have members (i : ℕ) (hi : i ∈ u :: (mid ++ [v])) : i ∈ K := by
      rcases (List.mem_cons.1 hi) with rfl | m
      · exact hu
      rcases List.mem_append.1 m with m | last
      · exact List.IsChain.backwards_concat_induction (fun z => z ∈ K) (u :: mid) chain
          (fun {_ _} ar _ => ar.1) hv i (List.mem_cons_of_mem u m)
      · exact (List.mem_singleton.1 last).symm ▸ hv
    exact ⟨mid, TreeRoute.of_chain tree failure.graph.oriented
      (failure.induced_tree theoremS ends girth tree large) nd members chain⟩

/-- Every proper interior vertex of the route is pure. -/
theorem TreeRoute.pure_middle (route : TreeRoute G K nodes) (o : Oriented G)
    (cubic : ∀ v ∈ supp G, deg G v = 3) {a b c : ℕ} (triple : [a,b,c] <:+: nodes) : Pure G b := by
  have nd := route.distinct.sublist triple.sublist
  have ac : a ≠ c := fun eq => (List.nodup_cons.1 nd).1 (by simp [eq])
  have steps := List.isChain_cons_cons.1 (route.chain.infix triple)
  exact ClosedBlockingTree.interior_pure o cubic steps.1.2.2.2
    (List.isChain_cons_cons.1 steps.2).1.2.2.1 ac

end Seven
