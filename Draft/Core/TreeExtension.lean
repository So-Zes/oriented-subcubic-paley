module

public import Draft.Core.RouteGeometry

@[expose] public section

/-!
# Extending simple routes in the finite blocking tree

At an endpoint every neighbour other than the next vertex extends the route.
Two routes with the same first edge can therefore be extended simultaneously
to a leaf, keeping both of their original tails.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ}

/-- Internal adjacency agrees with the double blocking edges throughout the tree. -/
structure TreeContext (G : Finset (ℕ × ℕ)) (K : Finset ℕ) : Prop where
  oriented : Oriented G
  cubic : ∀ x ∈ supp G, deg G x = 3
  tree : ClosedBlockingTree G K
  induced : ∀ {u v}, u ∈ K → v ∈ K → Nb G u v → Blocks G u v ∧ Blocks G v u

theorem CoreFailure.tree_context {n : ℕ} (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (tree : ClosedBlockingTree G K) (many : 1 < K.card) : TreeContext G K := by
  refine ⟨failure.graph.oriented, failure.graph.cubic, tree, ?_⟩
  intro u v hu hv nb
  by_cases large : 3 ≤ K.card
  · exact failure.induced_tree theoremS ends girth tree large hu hv nb
  obtain ⟨w, hw, uw⟩ := tree.source.outgoing many hu
  have eq : v = w := by
    by_contra ne
    exact large (Finset.two_lt_card.2 ⟨u, hu, v, hv, w, hw,
      failure.graph.oriented.ne_of_nb nb, failure.graph.oriented.ne_of_nb uw.nb, ne⟩)
  subst w
  exact ⟨uw, tree.reciprocal hu hv uw⟩

/-- A leaf has precisely one neighbour in the whole tree. -/
def TreeLeaf (G : Finset (ℕ × ℕ)) (K : Finset ℕ) (u : ℕ) : Prop :=
  ∃ v ∈ K, Nb G u v ∧ ∀ w ∈ K, Nb G u w → w = v

/-- A branch has all three of its ambient neighbours in the tree. -/
def TreeBranch (G : Finset (ℕ × ℕ)) (K : Finset ℕ) (u : ℕ) : Prop :=
  ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, Star G u a b c

theorem TreeRoute.length_le {nodes : List ℕ} (route : TreeRoute G K nodes) : nodes.length ≤ K.card := by
  rw [← List.toFinset_card_of_nodup route.distinct]
  exact Finset.card_le_card (fun _ h => route.inside _ (List.mem_toFinset.1 h))

/-- Choose a longest route among an arbitrarily indexed, nonempty family. -/
theorem TreeRoute.longest {ι : Type*} (word : ι → List ℕ) (ok : ι → Prop)
    (valid : ∀ i, ok i → TreeRoute G K (word i)) (exists_ok : ∃ i, ok i) :
    ∃ i, ok i ∧ ∀ j, ok j → (word j).length ≤ (word i).length := by
  classical
  let P := fun k => ∃ i, ok i ∧ (word i).length = k
  obtain ⟨i, hi⟩ := exists_ok
  have ex : P (word i).length := ⟨i, hi, rfl⟩
  obtain ⟨best, feasible, size⟩ := Nat.findGreatest_spec (P := P) ((valid i hi).length_le) ex
  refine ⟨best, feasible, fun j hj => ?_⟩
  rw [size]
  exact Nat.le_findGreatest ((valid j hj).length_le) (show P (word j).length from ⟨j, hj, rfl⟩)

theorem TreeContext.infix (ctx : TreeContext G K) {sub nodes : List ℕ}
    (route : TreeRoute G K nodes) (h : sub <:+: nodes) : TreeRoute G K sub :=
  TreeRoute.of_chain ctx.tree ctx.oriented ctx.induced (route.distinct.sublist h.sublist)
    (fun _ hm => route.inside _ (h.subset hm)) (route.chain.infix h)

theorem TreeContext.edge (ctx : TreeContext G K) {u v : ℕ} (hu : u ∈ K) (hv : v ∈ K)
    (uv : Nb G u v) : TreeRoute G K [u,v] := by
  apply TreeRoute.of_chain ctx.tree ctx.oriented ctx.induced
  · simpa using ctx.oriented.ne_of_nb uv
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hx.elim (fun e => e ▸ hu) (fun e => e ▸ hv)
  · exact List.isChain_cons_cons.2 ⟨⟨hu,hv,ctx.induced hu hv uv⟩, by simp⟩

theorem TreeContext.extend (ctx : TreeContext G K) {u v w : ℕ} {tail : List ℕ}
    (route : TreeRoute G K (u :: v :: tail)) (hw : w ∈ K) (uw : Nb G u w) (wv : w ≠ v) :
    TreeRoute G K (w :: u :: v :: tail) := by
  have hu := route.inside u (by simp)
  apply TreeRoute.of_chain ctx.tree ctx.oriented ctx.induced
  · exact List.nodup_cons.2 ⟨fun old => wv (route.head_neighbour old uw), route.distinct⟩
  · intro x hx
    rcases List.mem_cons.1 hx with eq | old
    · exact eq ▸ hw
    · exact route.inside _ old
  · exact List.isChain_cons_cons.2 ⟨⟨hw,hu,ctx.induced hw hu uw.symm⟩, route.chain⟩

/-- Extend two paths sharing their first directed edge up to a common leaf.
Both returned paths have exactly the same new prefix. -/
theorem TreeContext.extend_two (ctx : TreeContext G K) {u v : ℕ} {s t : List ℕ}
    (left : TreeRoute G K (u :: v :: s)) (right : TreeRoute G K (u :: v :: t)) :
    ∃ pre leaf, (pre ++ u :: v :: s).head? = some leaf ∧ TreeLeaf G K leaf ∧
      TreeRoute G K (pre ++ u :: v :: s) ∧ TreeRoute G K (pre ++ u :: v :: t) := by
  classical
  by_cases stop : ∀ w ∈ K, Nb G u w → w = v
  · exact ⟨[],u,rfl,⟨v, left.inside _ (by simp), (List.isChain_cons_cons.1 left.chain).1.2.2.1.nb,
      stop⟩,left,right⟩
  push Not at stop
  obtain ⟨w, hw, uw, ne⟩ := stop
  have left' := ctx.extend left hw uw ne
  have right' := ctx.extend right hw uw ne
  obtain ⟨pre, leaf, head, last, a, b⟩ := ctx.extend_two left' right'
  exact ⟨pre ++ [w],leaf,by simpa using head,last,by simpa using a,by simpa using b⟩
termination_by K.card - (u :: v :: s).length
decreasing_by
  have bound := left'.length_le
  simp only [List.length_cons] at bound ⊢
  omega

end Seven
