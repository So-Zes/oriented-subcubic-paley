import Draft.Core.BlockingDichotomy
import Draft.Core.CleanCycle
import Draft.Core.SingletonTree
import Draft.Core.TwoSiteTree
import Draft.Core.EndFacts
import Draft.Core.SquareConclusion
import Draft.Core.ThetaFive
import Draft.Core.OverlapColour
import Draft.Core.ThroughPentagon

/-! # The surviving source component of a least failure -/

namespace Seven

/-- The four- and five-cycle surgeries supply the geometry needed at a source
of the blocking relation. The cycle, singleton and two-vertex alternatives
each contradict minimality, so the source is a closed tree on at least
three vertices of the original support. -/
theorem CoreFailure.large_blocking_source {n G} (failure : CoreFailure n G)
    (small : Stmt.ObstructionTheorem) :
    Girth5 G ∧ NoSharedPentagon G ∧ PentagonBlocks G ∧
      ∃ K ⊆ supp G, 3 ≤ K.card ∧ ClosedBlockingTree G K := by
  have girth := failure.girth_of_obstruction_theorem small
  have theta := Theta.no_theta failure small obstruction_tip_square girth
  have apart := PentagonUnion.separated failure small obstruction_tip_square girth theta
  refine ⟨girth, apart, Through.blocks failure small girth apart, ?_⟩
  obtain ⟨K, inside, tree | ⟨sign, root, tail, cycle⟩⟩ :=
    failure.blocking_dichotomy small short_after_erase girth
  · have positive := Finset.card_pos.2 tree.source.nonempty
    have one : K.card ≠ 1 := fun h => failure.no_singleton_tree small girth apart inside h tree
    have two : K.card ≠ 2 := fun h => failure.no_two_tree small girth apart h tree
    exact ⟨K, inside, by omega, tree⟩
  · exact (failure.no_clean_cycle small girth apart cycle).elim

end Seven
