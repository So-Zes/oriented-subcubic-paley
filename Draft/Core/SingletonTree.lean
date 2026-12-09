module

public import Draft.Core.FourMarks
public import Draft.Core.SmoothClaw
public import Draft.Core.ClosedComponent

@[expose] public section

/-!
# Exclusion of a singleton closed tree

Smooth the three exterior arms, apply the four-mark bound and Theorem S,
and use the common label of the three permitted sets to restore the claw.
-/

namespace Seven
open MarkTable

theorem CoreFailure.map_few_marks {n G} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (girth : Girth5 G) (sep : NoSharedPentagon G) {X : Finset ℕ} (p : SmoothFamily G X)
    (sub : X ⊆ supp G) (ne : X.Nonempty) (few : p.arms.card ≤ 3) : Maps p.graph := by
  obtain ⟨o,sc,small⟩ := p.legal h.graph.oriented h.subcubic girth sub ne
  apply h.map_smaller s o sc small
  apply (p.subdivision h.graph.oriented girth).obstruction_free girth sep
  have := Finset.card_image_le (f := p.edge) (s := p.arms)
  change (p.arms.image p.edge).card < 4
  omega

/-- Proposition 9.3. -/
theorem CoreFailure.no_singleton_tree {n G} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (girth : Girth5 G) (sep : NoSharedPentagon G) {K : Finset ℕ}
    (sub : K ⊆ supp G) (one : K.card = 1) : ¬ ClosedBlockingTree G K := by
  obtain ⟨v,rfl⟩ := Finset.card_eq_one.1 one
  intro tree
  have hv : v ∈ supp G := sub (Finset.mem_singleton_self v)
  have smooth (a : ℕ) (nb : Nb G v a) : ¬ Blocks G a v :=
    tree.exterior_smooth (by simpa using (h.graph.oriented.ne_of_nb nb).symm) (Finset.mem_singleton_self v)
  obtain ⟨claw⟩ := exists_smooth_claw h.graph girth smooth
  have vertices : ball1 G v ⊆ supp G := Finset.insert_subset hv (fun a ha => (mem_nbs.1 ha).right_mem)
  have few : claw.family.arms.card = 3 := by
    rw [claw.arms_eq, ← deg_eq_card_nbs h.graph.oriented, h.graph.cubic v hv]
  exact h.bad (claw.restore h.graph.oriented (h.graph.cubic v hv)
    (h.map_few_marks s girth sep claw.family vertices (Finset.insert_nonempty ..) few.le))

end Seven
