module

public import Draft.Core.Induction

@[expose] public section

/-!
# Source components of the blocking relation

On a finite nonempty support, choose a vertex with a smallest set of
predecessors under reachability. Every vertex in this predecessor set has
the same predecessors. All walks witnessing strong connectivity can be
taken in the resulting set.
-/

namespace Seven

variable {V : Type*} {R : V → V → Prop} {K U : Finset V}

/-- Restrict a relation to arcs whose two endpoints lie in the given set. -/
def Within (K : Finset V) (R : V → V → Prop) (u v : V) : Prop :=
  u ∈ K ∧ v ∈ K ∧ R u v

/-- A nonempty strongly connected set that no arc enters from outside. -/
structure SourceComponent (R : V → V → Prop) (K : Finset V) : Prop where
  nonempty : K.Nonempty
  strong : ∀ u ∈ K, ∀ v ∈ K, Relation.ReflTransGen (Within K R) u v
  closed : ∀ {u v}, R u v → v ∈ K → u ∈ K

/-- Incoming closure pulls an entire walk into the set from its final vertex. -/
theorem within_of_end_mem (closed : ∀ {u v}, R u v → v ∈ K → u ∈ K)
    {u v : V} (walk : Relation.ReflTransGen R u v) (hv : v ∈ K) :
    u ∈ K ∧ Relation.ReflTransGen (Within K R) u v := by
  induction walk with
  | refl => exact ⟨hv, .refl⟩
  | tail _ edge ih =>
    obtain ⟨hu, path⟩ := ih (closed edge hv)
    exact ⟨hu, path.tail ⟨closed edge hv, hv, edge⟩⟩

/-- A finite support of tails suffices, including isolated elements of the
support. Vertices outside the support carry no outgoing arc. -/
theorem exists_source_component (R : V → V → Prop) (U : Finset V) (hu : U.Nonempty)
    (tails : ∀ {u v}, R u v → u ∈ U) : ∃ K ⊆ U, SourceComponent R K := by
  classical
  let pred (v : V) := U.filter (fun u => Relation.ReflTransGen R u v)
  obtain ⟨v, hv, minimal⟩ := U.exists_min_image (fun v => (pred v).card) hu
  let K := pred v
  have vK : v ∈ K := Finset.mem_filter.2 ⟨hv, .refl⟩
  have same (w : V) (hw : w ∈ K) : pred w = K := by
    obtain ⟨hwU, wv⟩ := Finset.mem_filter.1 hw
    apply Finset.eq_of_subset_of_card_le _ (minimal w hwU)
    intro z hz
    obtain ⟨hzU, zw⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨hzU, zw.trans wv⟩
  have closed {u w : V} (uw : R u w) (hw : w ∈ K) : u ∈ K :=
    Finset.mem_filter.2 ⟨tails uw, (Finset.mem_filter.1 hw).2.head uw⟩
  refine ⟨K, Finset.filter_subset .., ⟨⟨v, vK⟩, ?_, closed⟩⟩
  intro u uK w wK
  have uw : u ∈ pred w := (same w wK).symm ▸ uK
  exact (within_of_end_mem closed (Finset.mem_filter.1 uw).2 wK).2

theorem CoreFailure.source_component {n G} (failure : CoreFailure n G) :
    ∃ K ⊆ supp G, SourceComponent (Blocks G) K :=
  exists_source_component _ _ failure.support_nonempty (fun {_ _} edge => edge.1.left_mem)

namespace SourceComponent

/-- A property propagated along internal arcs holds on the whole component
once it holds at one vertex. -/
theorem propagate (comp : SourceComponent R K) {u : V} (hu : u ∈ K) (P : V → Prop)
    (initial : P u) (step : ∀ {i j}, Within K R i j → P i → P j) :
    ∀ v ∈ K, P v := by
  have all {v : V} (path : Relation.ReflTransGen (Within K R) u v) : P v := by
    induction path with
    | refl => exact initial
    | tail _ edge ih => exact step edge ih
  exact fun v hv => all (comp.strong u hu v hv)

/-- Every vertex of a nonsingleton component has an internal successor. -/
theorem outgoing (comp : SourceComponent R K) (large : 1 < K.card) {v : V} (hv : v ∈ K) :
    ∃ w ∈ K, R v w := by
  obtain ⟨u, hu, ne⟩ := Finset.exists_mem_ne large v
  obtain ⟨w, step, _⟩ := (comp.strong v hv u hu).cases_head.resolve_left ne.symm
  exact ⟨w, step.2.1, step.2.2⟩

/-- In components of at most two vertices, every internal arc is reciprocal. -/
theorem reciprocal_of_small (comp : SourceComponent R K) (small : K.card ≤ 2)
    (ir : ∀ v, ¬ R v v) {u v : V} (hu : u ∈ K) (hv : v ∈ K) (uv : R u v) : R v u := by
  classical
  have ne : u ≠ v := by rintro rfl; exact ir _ uv
  have pair : ({u, v} : Finset V) = K := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      rcases Finset.mem_insert.1 hw with rfl | wv
      · exact hu
      · rwa [Finset.mem_singleton.1 wv]
    · simpa [ne] using small
  obtain ⟨w, vw, _⟩ := (comp.strong v hv u hu).cases_head.resolve_left ne.symm
  rcases (show w = u ∨ w = v by simpa [← pair] using vw.2.1) with rfl | rfl
  · exact vw.2.2
  · exact False.elim (ir _ vw.2.2)

end SourceComponent
end Seven
