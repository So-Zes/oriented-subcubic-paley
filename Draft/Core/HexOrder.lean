module

public import Draft.Core.HexSites
public import Draft.Core.RouteIntervals
public import Draft.Core.TrackWires

@[expose] public section

/-!
# A hexagon with its four sites ordered on the actual legs

Name the earlier pair so its sink is at `j` and its source at zero. The
other run has sites `k,l`, with either polarity. Each of the three gaps
has at least two edges of the original tree.
-/

namespace Seven.OppositeMarks

open AlternatingPath

variable {G : Arcs} {K : Finset ℕ} {v p : Fin 6 → ℕ} {site : ℕ → ℕ} {D j k l : ℕ} {src : Bool}

structure HexOrder (G : Arcs) (K : Finset ℕ) (p : Fin 6 → ℕ) (D : ℕ) (site : ℕ → ℕ)
    (j k l : ℕ) (src : Bool) : Prop where
  route : Seven.RouteIndex G K D site
  positive : 0 < j
  firstGap : j < k
  lastGap : k < l
  bound : l ≤ D
  start : site 0 = p 2
  sink : site j = p 1
  next : site k = (if src then p 5 else p 4)
  last : site l = (if src then p 4 else p 5)

private theorem no_sink_neighbour {u x a b : ℕ} (o : Oriented G) (uPure : Pure G u) (xPure : Pure G x)
    (au : (a,u) ∈ G) (bx : (b,x) ∈ G) : ¬ Nb G u x := by
  intro edge
  have h := pure_direction o uPure (sarc_false.2 au) edge
  have k := pure_direction o xPure (sarc_false.2 bx) edge.symm
  exact Bool.noConfusion (h.unique o k.symm)

theorem HexOrder.spacing (P : HexOrder G K p D site j k l src) (H : OppositeRuns G K v p)
    (ctx : TreeContext G K) (d : Subcubic G) (girth : Girth5 G) (pent : PentagonBlocks G) (clean : NoGoodRun G K) :
    2 ≤ j ∧ j+2 ≤ k ∧ k+2 ≤ l := by
  obtain ⟨route,pos,prec,follow,bound,start,sink,near,last⟩ := P
  have forward (a b : ℕ) (ha : a < D) (eq : a+1 = b) : Nb G (site a) (site b) := eq ▸ route.next a ha
  have aGap : 2 ≤ j := by
    by_contra! small
    apply OppositeRuns.run_gap H.first girth
    simpa only [start,sink] using (forward 0 j (by omega) (by omega)).symm
  have jl : j+2 ≤ k := by
    by_contra! small
    have step := forward j k (by omega) (by omega)
    have h₁ := route.internal j (by omega) pos
    have h₂ := route.internal k (by omega) (by omega)
    obtain ⟨a,_,c,_⟩ := H.rays clean
    cases src with
    | false =>
      rw [sink] at h₁ step
      rw [near] at h₂ step
      exact no_sink_neighbour ctx.oriented h₁ h₂ a c step
    | true => exact H.gap ctx d clean girth pent (by simpa only [sink,near,ite_true] using step)
  have kl : k+2 ≤ l := by
    by_contra! small
    have step := forward k l (by omega) (by omega)
    cases src with
    | false => exact OppositeRuns.run_gap H.second girth (by simpa only [near,last,Bool.false_eq_true,ite_false] using step)
    | true => exact OppositeRuns.run_gap H.second girth (by simpa only [near,last,ite_true] using step.symm)
  exact ⟨aGap,jl,kl⟩

end Seven.OppositeMarks
