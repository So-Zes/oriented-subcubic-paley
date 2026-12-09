module

public import Draft.Core.LegReductionData
public import Draft.Core.SelectedMoves

@[expose] public section

/-! # Selecting an oriented smaller clustered exterior in a minimal failure -/

namespace Seven.LegCut

open Finset InducedClusters

variable {G : ArcPin.ArcSet} {K : Finset ℕ} {u w : ℕ} {mid : List ℕ} {branch : Option (ℕ × ℕ)}
    {legs : TreeLegs G K u w mid branch} {girth : Girth5 G}

/-- Every closed tree with at least three vertices has this actual clustered, smaller exterior. -/
theorem CoreFailure_reduction {n : ℕ} (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (noMap : Stmt.ObstructionNoMap) (attach : ObstructionAttachment) (ends : ShortAfterErase)
    (tips : ObstructionTipSquare) (girth : Girth5 G) (sep : NoSharedPentagon G)
    (pent : PentagonBlocks G) (ctx : TreeContext G K) (hK : K ⊆ supp G) (many : 1<K.card)
    (clean : NoGoodRun G K) :
    ∃ (u w : ℕ) (mid : List ℕ) (branch : Option (ℕ × ℕ)) (legs : TreeLegs G K u w mid branch) (sel : (legs.runIndex girth).Selection),
      let C := catalog sel ctx failure.subcubic clean
      Oriented C.family.graph ∧ Subcubic C.family.graph ∧ SameSupport C.family.graph ∧
      Nonempty (PathReduction G (shores C.family.graph).card) := by
  obtain ⟨v,z,inner,choice,L⟩ := ctx.legs many
  let I := L.runIndex girth
  have selected : Nonempty I.Selection := by
    rcases I.choose with ⟨e,spec⟩ | ⟨e,spec⟩ | spec
    · exact ⟨.left e spec⟩
    · exact ⟨.right e spec⟩
    · exact ⟨.full spec⟩
  obtain ⟨sel⟩ := selected
  let C := catalog sel ctx failure.subcubic clean
  obtain ⟨oH,dH,_⟩ := legal sel failure theoremS ends tips sep pent ctx clean
  have same := sameSupport failure theoremS noMap attach tips oH dH (strict C hK)
  exact ⟨v,z,inner,choice,L,sel,oH,dH,same,⟨reduction C ctx failure.subcubic clean hK oH dH same⟩⟩

end Seven.LegCut
