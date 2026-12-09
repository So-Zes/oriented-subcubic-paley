module

public import Draft.Core.PureCycle
public import Draft.Core.SourceComponent

@[expose] public section

/-!
# Source components containing a pure vertex

A pure vertex reciprocates every internal blocking arc at its neighbours.
Along an internal walk starting from a pure vertex, one can therefore
reciprocate each step. At a mixed vertex reached by a reciprocal step the
only outgoing arc is the return to its predecessor. Thus the internal graph
is connected by double arcs. A cycle would contain a pure vertex, contrary
to Theorem 8.1.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {n : ℕ}

/-- The tree alternative of Theorem 8.2, with acyclicity expressed on lists
of distinct vertices and connectedness supplied by the source component. -/
structure ClosedBlockingTree (G : Finset (ℕ × ℕ)) (K : Finset ℕ) : Prop where
  source : SourceComponent (Blocks G) K
  reciprocal : ∀ {u v}, u ∈ K → v ∈ K → Blocks G u v → Blocks G v u
  acyclic : ∀ {p a x : ℕ} {rest : List ℕ}, (p :: a :: x :: rest).Nodup →
    ¬ (p :: a :: x :: (rest ++ [p])).IsChain (Within K (Blocks G))

namespace ClosedBlockingTree

/-- The double blocking arcs connect any two vertices of the tree. -/
theorem connected (tree : ClosedBlockingTree G K) {u v : ℕ} (hu : u ∈ K) (hv : v ∈ K) :
    Relation.ReflTransGen (Within K fun i j => Blocks G i j ∧ Blocks G j i) u v :=
  Relation.ReflTransGen.mono (r := Within K (Blocks G)) (fun _ _ edge =>
    ⟨edge.1, edge.2.1, edge.2.2, tree.reciprocal edge.1 edge.2.1 edge.2.2⟩)
    u v (tree.source.strong u hu v hv)

theorem exterior_smooth (tree : ClosedBlockingTree G K) {u v : ℕ} (hu : u ∉ K) (hv : v ∈ K) :
    ¬ Blocks G u v := fun b => hu (tree.source.closed b hv)

/-- Any vertex with two different tree neighbours is pure. -/
theorem interior_pure (o : Oriented G) (cubic : ∀ v ∈ supp G, deg G v = 3)
    {u v w : ℕ} (uv : Blocks G u v) (uw : Blocks G u w) (vw : v ≠ w) : Pure G u := by
  by_contra mixed
  exact vw (blocks_unique o (cubic u uv.nb.left_mem) mixed uv uw)

/-- In a nonsingleton closed tree, a mixed vertex blocks its unique tree
neighbour. The same vertex is its minority neighbour in all of G. -/
theorem mixed_leaf (tree : ClosedBlockingTree G K) (o : Oriented G)
    (cubic : ∀ v ∈ supp G, deg G v = 3) (large : 1 < K.card)
    {u : ℕ} (hu : u ∈ K) (mixed : ¬ Pure G u) :
    ∃ v ∈ K, Blocks G u v ∧ ∀ w, Blocks G u w → w = v := by
  obtain ⟨v, hv, uv⟩ := tree.source.outgoing large hu
  exact ⟨v, hv, uv, fun w uw => blocks_unique o (cubic u uv.nb.left_mem) mixed uw uv⟩

end ClosedBlockingTree

/-- A neighbour in the same strongly connected component must block a pure
vertex. Otherwise its first blocking step on a simple return path violates
Lemma 10.1. -/
theorem CoreFailure.blocks_pure_of_same_component (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (comp : SourceComponent (Blocks G) K) {p q : ℕ} (hp : p ∈ K) (hq : q ∈ K)
    (pure : Pure G p) (adj : Nb G p q) : Blocks G q p := by
  by_contra no
  obtain ⟨l, nd, chain, start, finish⟩ := simple_chain_of_reachable (comp.strong q hq p hp)
  cases l with
  | nil => simp at start
  | cons u tail =>
    have uq : u = q := Option.some.inj start
    subst u
    cases tail with
    | nil =>
      exact (failure.graph.oriented.ne_of_nb adj).symm (by simpa using finish)
    | cons x xs =>
      have qx := (List.isChain_cons_cons.1 chain).1.2.2
      have xp : x ≠ p := by rintro rfl; exact no qx
      have q_out := (List.nodup_cons.1 nd).1
      have endsAt : (x :: xs).getLast? = some p := by simpa using finish
      have route : (x :: xs).IsChain (fun v w => v ≠ q ∧ w ≠ q ∧ Blocks G v w) :=
        (List.isChain_cons.1 chain).2.imp_of_mem_imp fun i j hi hj edge =>
          ⟨fun e => q_out (e ▸ hi), fun e => q_out (e ▸ hj), edge.2.2⟩
      exact failure.no_blocking_walk_avoiding theoremS ends girth pure adj qx.nb xp
        (List.relationReflTransGen_of_exists_isChain_cons xs route
          (List.getLast_of_getLast?_eq_some endsAt))

/-- Reciprocal internal blocking arcs are the edges of a tree. -/
theorem CoreFailure.closed_tree_of_reciprocal (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (comp : SourceComponent (Blocks G) K)
    (recip : ∀ {u v}, u ∈ K → v ∈ K → Blocks G u v → Blocks G v u) :
    ClosedBlockingTree G K := by
  refine ⟨comp, recip, ?_⟩
  intro p a x rest nd chain
  have pa := (List.isChain_cons_cons.1 chain).1
  have back := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 chain).2).2
  let last := (x :: rest).getLast (by simp)
  have lp : Within K (Blocks G) last p :=
    List.IsChain.rel_getLast_head_of_append (l₁ := x :: rest) (l₂ := [p]) back (by simp) (by simp)
  have ne : a ≠ last := by
    intro e
    exact (List.nodup_cons.1 (List.nodup_cons.1 nd).2).1 (e ▸ List.getLast_mem _)
  have pure := ClosedBlockingTree.interior_pure failure.graph.oriented failure.graph.cubic
    pa.2.2 (recip lp.1 lp.2.1 lp.2.2) ne
  exact failure.no_pure_blocking_cycle theoremS ends girth pure nd
    (chain.imp (fun _ _ ar => ar.2.2))

theorem CoreFailure.closed_tree_of_pure (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (comp : SourceComponent (Blocks G) K) {p : ℕ} (hp : p ∈ K) (pure : Pure G p) :
    ClosedBlockingTree G K := by
  let double := Within K fun i j => Blocks G i j ∧ Blocks G j i
  have back {u v : ℕ} (edge : Within K (Blocks G) u v) (path : Relation.ReflTransGen double p u) :
      Blocks G v u := by
    by_cases pu : Pure G u
    · exact failure.blocks_pure_of_same_component theoremS ends girth comp edge.1 edge.2.1 pu edge.2.2.nb
    · rcases path.cases_tail with pu_eq | ⟨z, _, prev⟩
      · exact False.elim (pu (by simpa only [pu_eq] using pure))
      · have vz := blocks_unique failure.graph.oriented (failure.graph.cubic u edge.2.2.nb.left_mem)
          pu edge.2.2 prev.2.2.2
        exact vz ▸ prev.2.2.1
  have reach := comp.propagate hp (fun u => Relation.ReflTransGen double p u) .refl
    (fun {_ _} edge path => path.tail ⟨edge.1, edge.2.1, edge.2.2, back edge path⟩)
  exact failure.closed_tree_of_reciprocal theoremS ends girth comp fun {_ _} hu hv uv =>
    back ⟨hu, hv, uv⟩ (reach _ hu)

theorem CoreFailure.closed_tree_of_small (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (comp : SourceComponent (Blocks G) K) (small : K.card ≤ 2) : ClosedBlockingTree G K :=
  failure.closed_tree_of_reciprocal theoremS ends girth comp
    (fun {_ _} hu hv uv => comp.reciprocal_of_small small
      (fun _ b => failure.graph.oriented.not_nb_self b.nb) hu hv uv)

end Seven
