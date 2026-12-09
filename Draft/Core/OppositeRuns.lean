module

public import Draft.Core.HexPairOrder
public import Draft.Core.LegRunIndex

@[expose] public section

/-!
# Two marked run arcs cannot be opposite in the selected reduction

The run-index keys are the actual directed middle arcs. Their four
reported tree sites fix the indices used by the graph contradiction.
Both truncations and the full reduction use the same theorem.
-/

namespace Seven

open AlternatingPath OppositeMarks

variable {G : Arcs} {K : Finset ℕ} {v p : Fin 6 → ℕ} {u w n : ℕ} {mid : List ℕ} {branch : Option (ℕ × ℕ)}

/-- Lemma 11.3 for the graph obtained by the actual selected arm reduction. -/
theorem OppositeRuns.impossible (H : OppositeRuns G K v p) (legs : TreeLegs G K u w mid branch)
    (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    (inner : ObstructionTipSquare) (girth : Girth5 G) (sep : NoSharedPentagon G) (pent : PentagonBlocks G)
    (ctx : TreeContext G K) (clean : NoGoodRun G K)
    (sel : (legs.runIndex girth).Selection) (left : sel.marked (v 1,v 2)) (right : sel.marked (v 4,v 5))
    (aIn : p 1 ∈ u :: (mid ++ [w])) (bIn : p 2 ∈ u :: (mid ++ [w]))
    (cIn : p 4 ∈ u :: (mid ++ [w])) (eIn : p 5 ∈ u :: (mid ++ [w])) : False := by
  let nodes := u :: (mid ++ [w])
  let D := mid.length+1
  let site := routeEntry nodes
  let pos := fun i => nodes.idxOf (p i)
  let P := legs.runIndex girth
  have length : nodes.length = D+1 := by simp [nodes,D]
  have bounded (i : Fin 6) (mem : p i ∈ nodes) : pos i ≤ D := by
    have h := List.idxOf_lt_length_of_mem mem
    dsimp only [pos]
    omega
  have name (i : Fin 6) (hi : p i ∈ nodes) : site (pos i) = p i := by
    change nodes[nodes.idxOf (p i)]! = p i
    rw [getElem!_pos nodes (nodes.idxOf (p i)) (List.idxOf_lt_length_of_mem hi)]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)
  have S : Positions G K p D site (pos 1) (pos 2) (pos 4) (pos 5) :=
    ⟨(legs.route.index ctx.oriented ctx.cubic).1,⟨bounded _ aIn,bounded _ bIn,bounded _ cIn,bounded _ eIn⟩,
      name _ aIn,name _ bIn,name _ cIn,name _ eIn⟩
  obtain ⟨_,ha,hb⟩ := legs.route.reported_sites aIn bIn H.first clean ctx.oriented failure.subcubic ctx.tree
  obtain ⟨_,hc,he⟩ := legs.route.reported_sites cIn eIn H.second clean ctx.oriented failure.subcubic ctx.tree
  have low₁ : P.lo (v 1,v 2) = min (pos 1) (pos 2) := by
    change min (nodes.idxOf _) (nodes.idxOf _) = _
    rw [ha,hb]
  have high₁ : P.hi (v 1,v 2) = max (pos 1) (pos 2) := by
    change max (nodes.idxOf _) (nodes.idxOf _) = _
    rw [ha,hb]
  have low₂ : P.lo (v 4,v 5) = min (pos 4) (pos 5) := by
    change min (nodes.idxOf _) (nodes.idxOf _) = _
    rw [hc,he]
  have high₂ : P.hi (v 4,v 5) = max (pos 4) (pos 5) := by
    change max (nodes.idxOf _) (nodes.idxOf _) = _
    rw [hc,he]
  have dis : P.DisjointEnds (v 1,v 2) (v 4,v 5) := by
    rw [RunIndex.DisjointEnds,low₁,low₂,high₁,high₂]
    exact S.separate (H.sites_distinct ctx failure.subcubic clean girth pent)
  have ordered := sel.order left right dis
  change P.Across (v 1,v 2) (v 4,v 5) ∨ P.Across (v 4,v 5) (v 1,v 2) at ordered
  simp only [RunIndex.Across,low₁,low₂,high₁,high₂] at ordered
  rcases ordered with ⟨ahead,border⟩ | ⟨ahead,border⟩
  · exact S.across H ahead border failure theoremS ends inner girth sep pent ctx clean
  · exact S.rotated.across H.rotated ahead border failure theoremS ends inner girth sep pent ctx clean

end Seven
