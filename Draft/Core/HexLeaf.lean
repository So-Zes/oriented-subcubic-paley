module

public import Draft.Core.HexInterval

@[expose] public section

/-!
# The final hexagon case at the earlier leaf

If both q and r send their third arcs out, the last interval case may
require the path from zero to j. At zero both arms point out. Its path
edge points out exactly in the pure case, as required by the two possible
initial rows of the finite path table.
-/

namespace Seven.OppositeMarks

open AlternatingPath

variable {G : Arcs} {K : Finset ℕ} {v p : Fin 6 → ℕ} {site : ℕ → ℕ} {D j k l n : ℕ} {src : Bool}

private theorem first_sign {w a b t : ℕ} (o : Oriented G) (star : Star G w a b t) (out : (w,a) ∈ G)
    (block : Blocks G w b) : ∃ kind, Admissible .leaf kind ∧ SArc G kind.pathOut w b ∧ SArc G kind.portOut w t := by
  obtain ⟨_,direction,remain⟩ := blocks_iff.1 block
  have sign := (sarc_true.2 out).unique o (remain a star.ab star.nb₁)
  have port : SArc G true w t := sign.symm ▸ remain t star.bc.symm star.nb₃
  by_cases step : (w,b) ∈ G
  · exact ⟨.source,.pureLeaf,sarc_true.2 step,port⟩
  · exact ⟨.mixed,.mixedLeaf,sarc_false.2 (star.nb₂.resolve_left step),port⟩

theorem HexOrder.leaf_case (P : HexOrder G K p D site j k l false) (H : OppositeRuns G K v p)
    (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    (inner : ObstructionTipSquare) (girth : Girth5 G) (sep : NoSharedPentagon G) (pent : PentagonBlocks G)
    (ctx : TreeContext G K) (clean : NoGoodRun G K) (qSign : SArc G true (v 0) (p 0)) (rSign : SArc G true (v 3) (p 3)) : False := by
  obtain ⟨jg,kg,lg⟩ := P.spacing H ctx failure.subcubic girth pent clean
  have bound := P.bound
  have start_at_zero : intervalSite site 0 = site := by funext i; simp [intervalSite]
  have index : Seven.RouteIndex G K j site := by
    simpa only [Nat.sub_zero,start_at_zero] using P.route.interval (Nat.zero_le j) (by omega : j ≤ D)
  obtain ⟨rim,qout,rout⟩ := H.outside ctx failure.subcubic clean
  obtain ⟨port,stars⟩ := index.ports ctx.oriented ctx.cubic (by omega) (rim 2) (rim 1)
    (P.start.symm ▸ (H.star 2).nb₃.symm) (P.sink.symm ▸ (H.star 1).nb₃.symm)
  have base : Star G (site 0) (v 2) (site 1) (port 0) := by
    simpa [prior,after,show 0 ≠ j by omega] using stars.star 0 (by omega)
  have blocker := (ctx.induced (index.inside 0 (by omega)) (index.inside 1 (by omega)) (index.next 0 (by omega))).1
  obtain ⟨kind,ok,first,firstPort⟩ := first_sign ctx.oriented base (P.start.symm ▸ (H.rays clean).2.1) blocker
  have inj {a b : ℕ} (aD : a ≤ D) (bD : b ≤ D) (ab : a ≠ b) : site a ≠ site b :=
    fun eq => ab (P.route.distinct _ aD _ bD eq)
  have zName : hexBoundary .leaf p .z = site k := P.next.symm
  have hName : hexBoundary .leaf p .h = site l := P.last.symm
  have remote (a : Axis) (i : ℕ) (hi : i ≤ j) : site i ≠ hexBoundary .leaf p a := by
    cases a
    · change site i ≠ p 0
      exact fun eq => qout (eq ▸ index.inside i hi)
    · change site i ≠ p 3
      exact fun eq => rout (eq ▸ index.inside i hi)
    · rw [zName]; exact inj (by omega) (by omega) (by omega)
    · rw [hName]; exact inj (by omega) bound (by omega)
  have T : HexTrack .leaf kind G K v p j site port := ⟨rfl,H,index,stars,P.start,P.sink,jg,remote,qSign,rSign,
    first,firstPort,P.route.internal j (by omega) (by omega)⟩
  exact T.impossible failure theoremS ends inner girth sep ctx clean ok (fun ne => False.elim (ne rfl))

/-- The directed hexagon is impossible in either ordering of its latter sites. -/
theorem HexOrder.impossible (P : HexOrder G K p D site j k l src) (H : OppositeRuns G K v p)
    (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    (inner : ObstructionTipSquare) (girth : Girth5 G) (sep : NoSharedPentagon G) (pent : PentagonBlocks G)
    (ctx : TreeContext G K) (clean : NoGoodRun G K) : False := by
  let q := dir G (v 0) (p 0)
  let r := dir G (v 3) (p 3)
  have qSign : SArc G q (v 0) (p 0) := sarc_dir (H.star 0).nb₃
  have rSign : SArc G r (v 3) (p 3) := sarc_dir (H.star 3).nb₃
  cases src with
  | true => exact P.interval_case H failure theoremS ends inner girth sep pent ctx clean (.source q r) qSign rSign
  | false =>
    cases hq : q <;> cases hr : r
    · exact P.interval_case H failure theoremS ends inner girth sep pent ctx clean .bothIn (hq ▸ qSign) (hr ▸ rSign)
    · exact P.interval_case H failure theoremS ends inner girth sep pent ctx clean .endOut (hq ▸ qSign) (hr ▸ rSign)
    · exact P.interval_case H failure theoremS ends inner girth sep pent ctx clean .startOut (hq ▸ qSign) (hr ▸ rSign)
    · exact P.leaf_case H failure theoremS ends inner girth sep pent ctx clean (hq ▸ qSign) (hr ▸ rSign)

end Seven.OppositeMarks
