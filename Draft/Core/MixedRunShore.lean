module

public import Draft.Core.MixedRunLayout
public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# The thirteen internal edges exhaust the mixed-run shore

One known exterior neighbour makes this ten-vertex shore proper. Its cut
has size at least three, so the cubic degree sum allows at most thirteen
internal edges. The named arcs already attain that bound.
-/

namespace Seven.MixedRunPatch

private def template (s t : Bool) : Finset (Fin 10 × Fin 10) :=
  (innerEdges.map fun e => if sign s t e then e else e.swap).toFinset

private theorem template_size : ∀ s t, (template s t).card = 13 := by decide +kernel
private theorem template_support : ∀ s t, supp (template s t) = Finset.univ := by decide +kernel

private theorem contacts : ∀ s t i, (Nb (template s t) 4 i ↔ i = 0 ∨ i = 2) ∧
    (Nb (template s t) 5 i ↔ i = 1 ∨ i = 3) := by decide +kernel

/-- The two ports already given by the tree route are exterior to the mixed
patch. The other two contacts are recovered from the degree and cut bounds. -/
structure Frame (G : Finset (ℕ × ℕ)) (x : Fin 10 → ℕ) (l r : ℕ) (s t : Bool) : Prop where
  inj : Function.Injective x
  leftOut : l ∉ range x
  rightOut : r ∉ range x
  inner : ∀ e ∈ innerEdges, SArc G (sign s t e) (x e.1) (x e.2)
  left : Nb G (x 7) l
  right : (x 9,r) ∈ G

variable {G : Finset (ℕ × ℕ)} {x : Fin 10 → ℕ} {l r : ℕ} {s t : Bool}

private theorem Frame.internal (F : Frame G x l r s t) : ren x (template s t) ⊆ inside G (range x) := by
  intro ed he
  obtain ⟨p, hp, rfl⟩ := mem_ren.1 he
  obtain ⟨q, hq, eq⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
  have arc := F.inner q hq
  have member : (x p.1,x p.2) ∈ G := by
    cases h : sign s t q with
    | false =>
      have pe : q.swap = p := by simpa only [h, Bool.false_eq_true, ite_false] using eq
      rw [← pe]
      exact sarc_false.1 (h ▸ arc)
    | true =>
      have pe : q = p := by simpa only [h, ite_true] using eq
      rw [← pe]
      exact sarc_true.1 (h ▸ arc)
  exact mem_inside.2 ⟨member, mem_range.2 ⟨_,rfl⟩, mem_range.2 ⟨_,rfl⟩⟩

/-- Every ambient edge between two named vertices is one of the prescribed
thirteen. An extra edge would leave only two incidences across a nontrivial cut. -/
private theorem Frame.saturated (F : Frame G x l r s t) (graph : C4C G) :
    inside G (range x) = ren x (template s t) := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le F.internal
  rw [card_ren F.inj.injOn, template_size]
  have full : supp (ren x (template s t)) = range x := by rw [supp_ren, template_support, range]
  have inc : range x ⊆ supp G := full ▸ supp_mono (F.internal.trans inside_subset)
  have proper : range x ⊂ supp G := Finset.ssubset_iff_subset_ne.2
    ⟨inc, fun eq => F.leftOut (eq.symm ▸ F.left.right_mem)⟩
  have low := graph.three _ proper ⟨x 0, mem_range.2 ⟨0,rfl⟩⟩
  have high := subcubic_cut (subcubic_of_supp (fun i hi => (graph.cubic i hi).le)) (range x)
  have ten : (range x).card = 10 := by rw [range, Finset.card_image_of_injective _ F.inj]; decide
  omega

/-- The two third neighbours at `z,z′` can now be used as exterior labels. -/
theorem Frame.complete (F : Frame G x l r s t) (graph : C4C G) : ∃ p, Layout G x p s t := by
  have within (i j : Fin 10) : Nb G (x i) (x j) ↔ Nb (template s t) i j := by
    have ni : x i ∈ range x := mem_range.2 ⟨i,rfl⟩
    have nj : x j ∈ range x := mem_range.2 ⟨j,rfl⟩
    have p : i ∈ supp (template s t) := by rw [template_support]; simp
    have q : j ∈ supp (template s t) := by rw [template_support]; simp
    rw [← nb_ren_iff F.inj.injOn p q, ← F.saturated graph, nb_inside]
    simp [ni, nj]
  have obtainSite {i a b : Fin 10} (ab : a ≠ b) (neigh : ∀ k, Nb (template s t) i k ↔ k = a ∨ k = b) :
      ∃ y, y ∉ range x ∧ Nb G (x i) y := by
    have ia := (within i a).2 ((neigh a).2 (Or.inl rfl))
    have ib := (within i b).2 ((neigh b).2 (Or.inr rfl))
    obtain ⟨y, star⟩ := exists_star₂ graph.oriented (graph.cubic _ ia.left_mem) ia ib (fun e => ab (F.inj e))
    refine ⟨y, ?_, star.nb₃⟩
    intro member
    obtain ⟨k, eq⟩ := mem_range.1 member
    rcases (neigh k).1 ((within i k).1 (eq.symm ▸ star.nb₃)) with rfl | rfl
    · exact star.ac eq
    · exact star.bc eq
  obtain ⟨y, hy, iy⟩ := obtainSite (i := 4) (a := 0) (b := 2) (by decide) (fun k => (contacts s t k).1)
  obtain ⟨z, hz, iz⟩ := obtainSite (i := 5) (a := 1) (b := 3) (by decide) (fun k => (contacts s t k).2)
  let p : Fin 4 → ℕ := ![y,z,l,r]
  refine ⟨p, F.inj, ?_, F.inner, ?_, F.right⟩
  · intro i j eq
    have xm : x i ∈ range x := mem_range.2 ⟨i,rfl⟩
    have no : p j ∉ range x := by fin_cases j <;> first | exact hy | exact hz | exact F.leftOut | exact F.rightOut
    exact no (eq.symm ▸ xm)
  · intro e he
    simp only [spokes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact iy
    · exact iz
    · exact F.left
    · exact Nb.of_mem F.right

theorem Frame.excluded {n : ℕ} (F : Frame G x l r s t) (failure : CoreFailure n G) : False := by
  obtain ⟨_, layout⟩ := F.complete failure.graph
  exact layout.excluded failure

end Seven.MixedRunPatch
