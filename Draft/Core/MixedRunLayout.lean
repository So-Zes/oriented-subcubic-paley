module

public import Draft.Core.MixedRunPatch
public import Draft.Core.Induction
public import Draft.Parts.Arcs.Sparse

@[expose] public section

/-!
# Embedding the mixed-leaf patch in a cubic graph

Two internal neighbours are specified at each site. The third is internal
or a boundary contact. Cubicity makes these neighbourhoods exhaustive,
without a distinctness assumption between different boundary vertices.
-/

namespace Seven.MixedRunPatch

abbrev Site := Fin 10 ⊕ Fin 4

structure IncidentSites where
  first : Fin 10
  second : Fin 10
  third : Site

def sites : Fin 10 → IncidentSites :=
  ![⟨3,7,.inl 4⟩, ⟨2,6,.inl 5⟩, ⟨1,9,.inl 4⟩, ⟨0,8,.inl 5⟩, ⟨0,2,.inr 0⟩,
    ⟨1,3,.inr 1⟩, ⟨7,1,.inl 8⟩, ⟨6,0,.inr 2⟩, ⟨6,3,.inl 9⟩, ⟨8,2,.inr 3⟩]

private def listed (i j : Fin 10) : Prop := (i,j) ∈ innerEdges ∨ (j,i) ∈ innerEdges

private instance (i j : Fin 10) : Decidable (listed i j) := by unfold listed; infer_instance

private def valid (i : Fin 10) : Prop :=
  let v := sites i
  v.first ≠ v.second ∧ listed i v.first ∧ listed i v.second ∧
  match v.third with
  | .inl j => v.first ≠ j ∧ v.second ≠ j ∧ listed i j
  | .inr j => (i,j) ∈ spokes

private instance (i : Fin 10) : Decidable (valid i) := by
  dsimp only [valid]
  cases (sites i).third <;> infer_instance

private theorem sites_valid : ∀ i, valid i := by decide +kernel

variable {G : Finset (ℕ × ℕ)} {x : Fin 10 → ℕ} {p : Fin 4 → ℕ} {s t : Bool}

/-- Each of the thirteen specified internal arcs and four contacts occurs.
Only the final contact has a prescribed direction. -/
structure Layout (G : Finset (ℕ × ℕ)) (x : Fin 10 → ℕ) (p : Fin 4 → ℕ) (s t : Bool) : Prop where
  inj : Function.Injective x
  remote : ∀ i j, p j ≠ x i
  inner : ∀ e ∈ innerEdges, SArc G (sign s t e) (x e.1) (x e.2)
  boundary : ∀ e ∈ spokes, Nb G (x e.1) (p e.2)
  last : (x 9,p 3) ∈ G

/-- The neighbourhood description is enough for the general patch lemma. -/
theorem Layout.patch (layout : Layout G x p s t) (o : Oriented G) (d : Subcubic G) :
    Patch G x p innerEdges spokes := by
  refine ⟨layout.inj, layout.remote, ?_⟩
  have edge {i j : Fin 10} (h : listed i j) : Nb G (x i) (x j) :=
    h.elim (fun m => (layout.inner _ m).nb) (fun m => (layout.inner _ m).nb.symm)
  intro i w nb
  obtain ⟨diff, first, second, third⟩ := sites_valid i
  let loc : Site → ℕ := Sum.elim x p
  have endData :
      x (sites i).first ≠ loc (sites i).third ∧ x (sites i).second ≠ loc (sites i).third ∧
      Nb G (x i) (loc (sites i).third) ∧
        ((∃ j, loc (sites i).third = x j ∧ listed i j) ∨
          ∃ j, loc (sites i).third = p j ∧ (i,j) ∈ spokes) := by
    cases eq : (sites i).third with
    | inl j =>
      rw [eq] at third
      exact ⟨fun e => third.1 (layout.inj e), fun e => third.2.1 (layout.inj e), edge third.2.2,
        Or.inl ⟨j, rfl, third.2.2⟩⟩
    | inr j =>
      rw [eq] at third
      exact ⟨(layout.remote _ j).symm, (layout.remote _ j).symm, layout.boundary _ third,
        Or.inr ⟨j, rfl, third⟩⟩
  obtain ⟨x₃, y₃, nb₃, source⟩ := endData
  have star := star_of_three o (d (x i)) (fun eq => diff (layout.inj eq)) x₃ y₃
    (edge first) (edge second) nb₃
  rcases (star.nb w).1 nb with eq | eq | eq
  · exact Or.inl ⟨_, eq, first⟩
  · exact Or.inl ⟨_, eq, second⟩
  · exact eq.symm ▸ source

/-- Use the finite extension for the actual directions at the four contacts. -/
theorem Layout.maps (layout : Layout G x p s t) (o : Oriented G) (d : Subcubic G)
    (outside : Maps (del G (range x))) : Maps G := by
  obtain ⟨f, hf⟩ := outside
  obtain ⟨g, inner, outer⟩ := labels s t (dir G (x 4) (p 0)) (dir G (x 5) (p 1))
    (dir G (x 7) (p 2)) (f (p 0)) (f (p 1)) (f (p 2)) (f (p 3))
  apply (layout.patch o d).maps_dir o hf Finset.Subset.rfl g
  · intro e he
    rw [← (layout.inner e he).eq_dir o]
    exact inner e he
  · intro e he
    simp only [spokes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact outer.1
    · exact outer.2.1
    · exact outer.2.2.1
    · have sig := (sarc_true.2 layout.last).eq_dir o
      rw [← sig]
      exact incident_true.2 outer.2.2.2

/-- The resulting layout is impossible in a core failure. -/
theorem Layout.excluded {n : ℕ} (layout : Layout G x p s t) (failure : CoreFailure n G) : False := by
  have support := (layout.inner (0,3) (by decide +kernel)).nb.left_mem
  exact failure.bad (layout.maps failure.graph.oriented failure.subcubic (failure.graph.maps_del
    ⟨x 0, mem_range.2 ⟨0,rfl⟩, support⟩))

end Seven.MixedRunPatch
