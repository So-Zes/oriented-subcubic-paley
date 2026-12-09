module

public import Draft.Core.HexTrackRequest
public import Draft.Core.HexOrder

@[expose] public section

/-!
# The main interval between two separated run sites

The end ports of this track are exactly the preceding and the following
vertices of the full route. This supplies every inequality distinction
used by the seven interval cases of Lemma 11.3.
-/

namespace Seven.OppositeMarks

open AlternatingPath

variable {G : Arcs} {K : Finset ℕ} {v p : Fin 6 → ℕ} {site : ℕ → ℕ} {D j k l n : ℕ} {src q r : Bool} {m : Mode}

inductive IntervalMode : Bool → Bool → Bool → Mode → Prop where
  | source (q r : Bool) : IntervalMode true q r (.v2 q r)
  | bothIn : IntervalMode false false false .v1InIn
  | endOut : IntervalMode false false true .v1InOut
  | startOut : IntervalMode false true false .v1OutIn

private theorem IntervalMode.spec (mode : IntervalMode src q r m) :
    m.pentagon = false ∧ Admissible m .sink ∧ m.qOut = q ∧ m.rOut = r ∧ m.start.2 = 1 ∧
      m.finish.2 = (if src then 5 else 4) ∧ m.third.2 = 2 ∧ fourthIndex m = (if src then 4 else 5) := by
  cases mode
  · exact ⟨rfl,.otherSource _ _,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,.bothIn,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,.endOut,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,.startOut,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem HexOrder.interval_case (P : HexOrder G K p D site j k l src) (H : OppositeRuns G K v p)
    (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase)
    (inner : ObstructionTipSquare) (girth : Girth5 G) (sep : NoSharedPentagon G) (pent : PentagonBlocks G)
    (ctx : TreeContext G K) (clean : NoGoodRun G K) (mode : IntervalMode src q r m)
    (qSign : SArc G q (v 0) (p 0)) (rSign : SArc G r (v 3) (p 3)) : False := by
  obtain ⟨hex,ok,qs,rs,first,last,third,fourth⟩ := mode.spec
  obtain ⟨jg,kg,lg⟩ := P.spacing H ctx failure.subcubic girth pent clean
  have bound := P.bound
  let on := intervalSite site j
  have index : Seven.RouteIndex G K (k-j) on := P.route.interval (by omega) (by omega)
  have fst : on 0 = hexName p m.start.2 := by
    rw [first]
    exact P.sink
  have fin : on (k-j) = hexName p m.finish.2 := by
    rw [last]
    change site (j+(k-j)) = _
    rw [show j+(k-j)=k by omega]
    cases src <;> exact P.next
  have zName : hexBoundary m p .z = site 0 := by
    change hexName p m.third.2 = site 0
    rw [third]; exact P.start.symm
  have hName : hexBoundary m p .h = site l := by
    change hexName p (fourthIndex m) = site l
    rw [fourth]
    cases src <;> exact P.last.symm
  obtain ⟨rim,qout,rout⟩ := H.outside ctx failure.subcubic clean
  have startCap : Nb G (on 0) (hexName v m.start.2) := by
    rw [fst]
    exact (H.star _).nb₃.symm
  have endCap : Nb G (on (k-j)) (hexName v m.finish.2) := by
    rw [fin]
    exact (H.star _).nb₃.symm
  obtain ⟨port,stars⟩ := index.ports ctx.oriented ctx.cubic (by omega) (rim _) (rim _) startCap endCap
  have pins := stars.interval_ends P.route kg (by omega) (by omega) (rim _) (rim _)
  have inj {a b : ℕ} (aD : a ≤ D) (bD : b ≤ D) (ab : a ≠ b) : site a ≠ site b :=
    fun eq => ab (P.route.distinct _ aD _ bD eq)
  have remote (i : ℕ) (hi : i ≤ k-j) (a : Axis) : on i ≠ hexBoundary m p a := by
    cases a
    · change on i ≠ p 0
      exact fun e => qout (e ▸ index.inside i hi)
    · change on i ≠ p 3
      exact fun e => rout (e ▸ index.inside i hi)
    · rw [zName]; exact inj (by omega) (by omega) (by omega)
    · rw [hName]; exact inj (by omega) bound (by omega)
  have pureFirst : Pure G (on 0) := P.route.internal j (by omega) (by omega)
  have pureFinal : Pure G (on (k-j)) := P.route.internal (j+(k-j)) (by omega) (by omega)
  have cap : SArc G false (on 0) (v 1) := by
    change SArc G false (site j) (v 1)
    rw [P.sink]
    exact sarc_false.2 (H.rays clean).1
  have T : HexTrack m .sink G K v p (k-j) on port := ⟨hex,H,index,stars,fst,fin,by omega,fun a i hi => remote i hi a,
    qs.symm ▸ qSign,rs.symm ▸ rSign,pure_direction ctx.oriented pureFirst cap (index.next 0 (by omega)),
    pure_direction ctx.oriented pureFirst cap (stars.star 0 (by omega)).nb₃,pureFinal⟩
  apply T.impossible failure theoremS ends inner girth sep ctx clean ok
  intro _
  rw [pins.1,pins.2,zName,hName]
  exact ⟨P.route.inside _ (by omega),P.route.inside _ (by omega),inj (by omega) (by omega) (by omega),
    inj (by omega) (by omega) (by omega),inj (by omega) bound (by omega),
    inj (by omega) (by omega) (by omega),inj (by omega) bound (by omega)⟩

end Seven.OppositeMarks
