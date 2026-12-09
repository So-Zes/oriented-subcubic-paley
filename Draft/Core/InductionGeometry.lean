module

public import Draft.Core.BlockingDichotomy
public import Draft.Core.ThetaGeometry
public import Draft.Core.OverlapGeometry
public import Draft.Core.ThroughGeometry
public import Draft.Core.CleanCycle
public import Draft.Core.SingletonTree
public import Draft.Core.TwoSiteTree
public import Draft.Core.EndFacts

@[expose] public section

/-!
# The source component in the induction step

The three pentagon surgeries are applied to the same exact-order failure.
The resulting geometry is available on both branches of the blocking
dichotomy. The tree branch has three disjoint cardinality cases.
-/

namespace Seven
open PentagonUnion

theorem coreStep_of_surgery_rows (theoremS : Stmt.ObstructionTheorem)
    (girth : ∀ n G, CoreFailure n G → Girth5 G)
    (theta : Theta.NamedRows) (limbs : ThreeLimb.Library)
    (five : StrategyRows limbs Overlap.Slots5.layout) (six : StrategyRows limbs Overlap.Slots6.layout)
    (through : LimbMasks.Library) (colours : ∀ t : Through.Colour.Signs, ∃ a, Through.Colour.checked through t a = true)
    (frames : Through.Frame.ModelTable)
    (tree : ∀ n G K, CoreFailure n G → Girth5 G → NoSharedPentagon G → PentagonBlocks G →
      ClosedBlockingTree G K → K ⊆ supp G → 3 ≤ K.card → False) : Stmt.CoreStep := by
  apply coreStep_of_no_failure
  intro n G failure
  have g := girth n G failure
  have noTheta : NoTheta G := Theta.no_theta_of_rows theta failure theoremS obstruction_tip_square g
  have separated := separated_of_rows limbs five six failure theoremS obstruction_tip_square g noTheta
  have arms := Through.blocks_of_tables through colours frames failure theoremS g separated
  obtain ⟨K,covered,closed | ⟨sign,p,l,cycle⟩⟩ := failure.blocking_dichotomy theoremS short_after_erase g
  · by_cases one : K.card = 1
    · exact failure.no_singleton_tree theoremS g separated covered one closed
    by_cases two : K.card = 2
    · exact failure.no_two_tree theoremS g separated two closed
    have positive := Finset.card_pos.2 closed.source.nonempty
    exact tree n G K failure g separated arms closed covered (by omega)
  · exact failure.no_clean_cycle theoremS g separated cycle

end Seven
