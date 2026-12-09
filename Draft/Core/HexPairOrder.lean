module

public import Draft.Core.HexPositions

@[expose] public section

/-!
# Name-independent contradiction for ordered intervals of opposite runs

Either outside end can be the leaf and either physical run can be the
earlier interval. The physical indices certify that their four ordered
ends are disjoint, so that the selection theorem applies.
-/

namespace Seven.OppositeMarks

open AlternatingPath

variable {G : Arcs} {K : Finset ℕ} {v p : Fin 6 → ℕ} {site : ℕ → ℕ} {D a b c e n : ℕ}

private theorem Positions.left_leaf (P : Positions G K p D site a b c e) (H : OppositeRuns G K v p)
    (zero : min a b = 0) (ahead : max a b < min c e) (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (inner : ObstructionTipSquare) (girth : Girth5 G) (sep : NoSharedPentagon G)
    (pent : PentagonBlocks G) (ctx : TreeContext G K) (clean : NoGoodRun G K) : False := by
  by_cases at0 : b = 0
  · exact P.sink_right H at0 (by omega) failure theoremS ends inner girth sep pent ctx clean
  · exact P.reflect.sink_right H.reversed (by omega) (by omega) failure.reversed theoremS ends inner
      (girth5_rev.2 girth) sep.reversed pent.reversed ctx.reversed clean.reversed

theorem Positions.across (P : Positions G K p D site a b c e) (H : OppositeRuns G K v p)
    (ahead : max a b < min c e) (edge : min a b = 0 ∨ max c e = D) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (inner : ObstructionTipSquare)
    (girth : Girth5 G) (sep : NoSharedPentagon G) (pent : PentagonBlocks G) (ctx : TreeContext G K)
    (clean : NoGoodRun G K) : False := by
  rcases edge with left | right
  · exact P.left_leaf H left ahead failure theoremS ends inner girth sep pent ctx clean
  · obtain ⟨aD,bD,cD,eD⟩ := P.bounds
    exact P.reversePath.rotated.left_leaf H.rotated (by omega) (by omega) failure theoremS ends inner girth sep pent ctx clean

theorem Positions.separate (P : Positions G K p D site a b c e) (nd : [p 1,p 2,p 4,p 5].Nodup) :
    min a b ≠ min c e ∧ min a b ≠ max c e ∧ max a b ≠ min c e ∧ max a b ≠ max c e := by
  have ac : a ≠ c := fun eq => (List.nodup_cons.1 nd).1 (by simp [P.atA.symm.trans ((congrArg site eq).trans P.atC)])
  have ae : a ≠ e := fun eq => (List.nodup_cons.1 nd).1 (by simp [P.atA.symm.trans ((congrArg site eq).trans P.atE)])
  have bc : b ≠ c := fun eq => (List.nodup_cons.1 (List.nodup_cons.1 nd).2).1
    (by simp [P.atB.symm.trans ((congrArg site eq).trans P.atC)])
  have be : b ≠ e := fun eq => (List.nodup_cons.1 (List.nodup_cons.1 nd).2).1
    (by simp [P.atB.symm.trans ((congrArg site eq).trans P.atE)])
  omega

end Seven.OppositeMarks
