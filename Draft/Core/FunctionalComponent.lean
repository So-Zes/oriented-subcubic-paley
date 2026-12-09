module

public import Draft.Core.PureCycle
public import Draft.Core.SourceComponent

@[expose] public section

/-!
# The cycle of a functional strongly connected component

When each vertex has only one outgoing neighbour, a closed simple walk
already visits the entire strongly connected component. The list returned
here records which consecutive pairs, including the closing pair, are arcs.
-/

namespace Seven

variable {V : Type*} [DecidableEq V] {R : V → V → Prop} {K : Finset V}
  {root u v : V} {tail : List V}

/-- The vertices of a component in cyclic order, beginning with `root`. -/
structure CycleTrace (R : V → V → Prop) (K : Finset V) (root : V) (tail : List V) : Prop where
  distinct : (root :: tail).Nodup
  vertices : (root :: tail).toFinset = K
  chain : ((root :: tail) ++ [root]).IsChain (Within K R)

omit [DecidableEq V] in
private theorem cycle_follower {l : List V} (initial : root ∈ l) (member : u ∈ l) :
    ∃ v ∈ l, [u, v] <:+: (l ++ [root]) := by
  obtain ⟨pre, post, split⟩ := List.mem_iff_append.1 member
  cases post with
  | nil => exact ⟨root, initial, pre, [], by simp [split, List.append_assoc]⟩
  | cons w ws => exact ⟨w, by simp [split], pre, ws ++ [root], by simp [split, List.append_assoc]⟩

theorem CycleTrace.mem (trace : CycleTrace R K root tail) :
    u ∈ root :: tail ↔ u ∈ K := by rw [← trace.vertices, List.mem_toFinset]

/-- A consecutive pair of the cyclic list gives an internal arc, including
the pair crossing the end of the list. -/
theorem CycleTrace.consecutive (trace : CycleTrace R K root tail)
    (pair : [u, v] <:+: ((root :: tail) ++ [root])) : Within K R u v :=
  (List.isChain_cons_cons.1 (trace.chain.infix pair)).1

/-- In a functional component an arc is exactly a consecutive pair of this
cyclic list. Its second vertex is automatically inside the component. -/
theorem CycleTrace.arc_iff (trace : CycleTrace R K root tail)
    (unique : ∀ i ∈ K, ∀ j k, R i j → R i k → j = k) (hu : u ∈ K) :
    R u v ↔ [u, v] <:+: ((root :: tail) ++ [root]) := by
  constructor
  · intro uv
    obtain ⟨w, _, adjacent⟩ := cycle_follower (show root ∈ root :: tail by simp) (trace.mem.2 hu)
    have uw := (trace.consecutive adjacent).2.2
    exact unique u hu v w uv uw ▸ adjacent
  · exact fun adjacent => (trace.consecutive adjacent).2.2

theorem CycleTrace.length (trace : CycleTrace R K root tail) : (root :: tail).length = K.card := by
  rw [← trace.vertices, List.toFinset_card_of_nodup trace.distinct]

/-- A nontrivial component of a loopless relation with unique successors is
a directed cycle. Here the initial vertex can be chosen in advance. -/
theorem SourceComponent.functional_trace (comp : SourceComponent R K) (large : 1 < K.card)
    (ir : ∀ i, ¬ R i i) (unique : ∀ i ∈ K, ∀ j k, R i j → R i k → j = k)
    (hr : root ∈ K) : ∃ tail, CycleTrace R K root tail := by
  obtain ⟨q, hq, rq⟩ := comp.outgoing large hr
  obtain ⟨path, nd, chain, start, finish⟩ := simple_chain_of_reachable (comp.strong q hq root hr)
  obtain ⟨front, ending⟩ := List.getLast?_eq_some_iff.1 finish
  cases front with
  | nil =>
    have eq : root = q := by simpa [ending] using start
    exact False.elim (ir root (by simpa only [eq] using rq))
  | cons first rest =>
    have eq : first = q := by simpa [ending] using start
    subst first
    rw [ending] at nd chain
    let vertices := root :: q :: rest
    have rmem : root ∈ vertices := by simp [vertices]
    have cycle : (vertices ++ [root]).IsChain (Within K R) :=
      List.isChain_cons_cons.2 ⟨⟨hr, hq, rq⟩, chain⟩
    have into (i : V) (hi : i ∈ vertices) : i ∈ K :=
      List.IsChain.backwards_concat_induction (fun v => v ∈ K) vertices cycle
        (fun {_ _} ar _ => ar.1) hr i hi
    have out := comp.propagate hr (fun i => i ∈ vertices) rmem (fun {i j} ij hi => by
      obtain ⟨w, hw, pair⟩ := cycle_follower rmem hi
      have iw := (List.isChain_cons_cons.1 (cycle.infix pair)).1.2.2
      exact unique i ij.1 j w ij.2.2 iw ▸ hw)
    refine ⟨q :: rest, (List.nodup_append_comm (l₁ := q :: rest) (l₂ := [root])).1 nd, ?_, cycle⟩
    ext i
    exact List.mem_toFinset.trans ⟨into i, out i⟩

/-- Two vertices joined in both directions form the whole component if both
have unique outgoing neighbours. -/
theorem SourceComponent.card_le_two_of_mutual (comp : SourceComponent R K) {i j : V}
    (hi : i ∈ K) (ij : R i j) (ji : R j i)
    (unique_i : ∀ v w, R i v → R i w → v = w)
    (unique_j : ∀ v w, R j v → R j w → v = w) : K.card ≤ 2 := by
  have covered := comp.propagate hi (fun k => k = i ∨ k = j) (Or.inl rfl)
    (fun {_ k} step h => by
      rcases h with rfl | rfl
      · exact Or.inr (unique_i k j step.2.2 ij)
      · exact Or.inl (unique_j k i step.2.2 ji))
  have sub : K ⊆ {i,j} := fun k hk => by simpa using covered k hk
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le i {j}).trans (by simp))

end Seven
