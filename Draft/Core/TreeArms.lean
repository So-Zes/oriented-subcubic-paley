module

public import Draft.Core.BlockingDichotomy

@[expose] public section

/-!
# The arms and internal edges of a closed blocking tree

A mixed leaf has exactly one predecessor among the blocking arcs of its
component. An internal walk to that predecessor can avoid the leaf. Lemma
10.1 therefore rules out chords between mixed leaves. The same avoidance
argument gives the signs and the two mixed endpoints of every double arm.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {n : ℕ}

/-- A leaf with only the internal predecessor `p` can be avoided while walking
to `p` from any other vertex of the component. Stop upon first reaching `p`. -/
private theorem walk_to_predecessor (comp : SourceComponent (Blocks G) K) {u p v : ℕ}
    (hp : p ∈ K) (hv : v ∈ K) (vu : v ≠ u)
    (only : ∀ z ∈ K, Blocks G z u → z = p) :
    Relation.ReflTransGen (fun i j => i ≠ u ∧ j ≠ u ∧ Blocks G i j) v p := by
  let safe := fun z => Relation.ReflTransGen (fun i j => i ≠ u ∧ j ≠ u ∧ Blocks G i j) v z
  have prop {w : ℕ} (path : Relation.ReflTransGen (Within K (Blocks G)) v w) :
      safe p ∨ w ≠ u ∧ safe w := by
    induction path with
    | refl => exact Or.inr ⟨vu, .refl⟩
    | @tail i j _ ij ih =>
      rcases ih with hit | ⟨i_u, safe_i⟩
      · exact Or.inl hit
      · by_cases ju : j = u
        · have ip := only i ij.1 (ju ▸ ij.2.2)
          exact Or.inl (ip ▸ safe_i)
        · exact Or.inr ⟨ju, safe_i.tail ⟨i_u, ju, ij.2.2⟩⟩
  exact (prop (comp.strong v hv p hp)).elim id And.right

/-- Lemma 10.2(a). The underlying graph on a closed tree of at least three
vertices has precisely the tree edges. -/
theorem CoreFailure.induced_tree (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (girth : Girth5 G) (tree : ClosedBlockingTree G K)
    (large : 3 ≤ K.card) {u v : ℕ} (hu : u ∈ K) (hv : v ∈ K) (uv : Nb G u v) :
    Blocks G u v ∧ Blocks G v u := by
  have o := failure.graph.oriented
  have cubic := failure.graph.cubic
  have block : Blocks G u v := by
    by_contra no
    have mu : ¬ Pure G u := fun pure => no (pure.blocks uv)
    obtain ⟨p, hp, up, unique_u⟩ := tree.mixed_leaf o cubic (by omega) hu mu
    have pu := tree.reciprocal hu hp up
    have pure : Pure G p := by
      by_contra mp
      have bound := tree.source.card_le_two_of_mutual hu up pu
        (fun _ _ => blocks_unique o (cubic u up.nb.left_mem) mu)
        (fun _ _ => blocks_unique o (cubic p pu.nb.left_mem) mp)
      omega
    have vp : v ≠ p := by rintro rfl; exact no up
    have path := walk_to_predecessor tree.source hp hv (o.ne_of_nb uv).symm
      (fun z hz zu => unique_u z (tree.reciprocal hz hu zu))
    exact failure.no_blocking_walk_avoiding theoremS ends girth pure pu.nb uv vp path
  exact ⟨block, tree.reciprocal hu hv block⟩

/-- No exterior vertex adjacent to a pure site has a second neighbour in the
same strongly connected component. -/
theorem CoreFailure.arm_at_pure (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (girth : Girth5 G) (comp : SourceComponent (Blocks G) K)
    {p d : ℕ} (hp : p ∈ K) (hd : d ∉ K) (pure : Pure G p) (pd : Nb G p d)
    {v : ℕ} (hv : v ∈ K) (dv : Nb G d v) : v = p := by
  by_contra ne
  apply failure.no_blocking_walk_avoiding theoremS ends girth pure pd dv ne
  apply Relation.ReflTransGen.mono (r := Within K (Blocks G)) _ v p (comp.strong v hv p hp)
  intro i j edge
  exact ⟨fun e => hd (e ▸ edge.1), fun e => hd (e ▸ edge.2.1), edge.2.2⟩

/-- Lemma 10.2(b). An exterior vertex which touches the tree twice sees
exactly two mixed leaves; their incidences have the same sense. -/
theorem CoreFailure.double_arm (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (girth : Girth5 G) (tree : ClosedBlockingTree G K)
    {d u v : ℕ} (hd : d ∉ K) (hu : u ∈ K) (hv : v ∈ K) (uv : u ≠ v)
    (du : Nb G d u) (dv : Nb G d v) :
    ¬ Pure G u ∧ ¬ Pure G v ∧ (∃ s, SArc G s d u ∧ SArc G s d v) ∧
      ∀ w ∈ K, Nb G d w ↔ w = u ∨ w = v := by
  have o := failure.graph.oriented
  have cubic := failure.graph.cubic
  have mu : ¬ Pure G u := fun pure => uv.symm
    (failure.arm_at_pure theoremS ends girth tree.source hu hd pure du.symm hv dv)
  have mv : ¬ Pure G v := fun pure => uv
    (failure.arm_at_pure theoremS ends girth tree.source hv hd pure dv.symm hu du)
  obtain ⟨z, star⟩ := exists_star₂ o (cubic d du.left_mem) du dv uv
  obtain ⟨s, dvs, dzs⟩ := (star.not_blocks_iff o).1 (tree.exterior_smooth hd hu)
  obtain ⟨t, dut, dzt⟩ := (star.swap₁.not_blocks_iff o).1 (tree.exterior_smooth hd hv)
  have eq := Bool.not_inj (dzs.unique o dzt)
  have dus : SArc G s d u := eq ▸ dut
  have dz : Blocks G d z := star.rot.rot.blocks_iff.2 ⟨s, dus, dvs⟩
  refine ⟨mu, mv, ⟨s, dus, dvs⟩, fun w hw => ⟨fun nb => ?_, ?_⟩⟩
  · rcases (star.nb w).1 nb with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim ((tree.exterior_smooth hd hw) dz)
  · rintro (rfl | rfl)
    · exact du
    · exact dv

end Seven
