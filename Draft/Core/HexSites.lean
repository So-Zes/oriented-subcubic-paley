module

public import Draft.Core.OppositeHexagon

@[expose] public section

/-!
# Four distinct tree sites of the opposite hexagonal runs

An internal blocker fixes a common sign on all exterior arms at a site.
Equal same-sign sites or consecutive sites of opposite sign force a pentagon
whose through vertex has a smooth exterior neighbour.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {v p : Fin 6 → ℕ}

theorem ClosedBlockingTree.arm_sign {x a b : ℕ} {s t : Bool} (tree : ClosedBlockingTree G K)
    (o : Oriented G) (many : 1 < K.card) (hx : x ∈ K) (ha : a ∉ K) (hb : b ∉ K)
    (xa : SArc G s x a) (xb : SArc G t x b) : s = t := by
  obtain ⟨y,hy,blocked⟩ := tree.source.outgoing many hx
  obtain ⟨_,d,all⟩ := blocks_iff.1 blocked
  have left := xa.unique o (all a (fun e => ha (e.symm ▸ hy)) xa.nb)
  have right := xb.unique o (all b (fun e => hb (e.symm ▸ hy)) xb.nb)
  exact left.trans right.symm

namespace OppositeRuns

private theorem append_site {x : ℕ} {a b c d : Fin 6} (inj : Function.Injective v)
    (ring : ∀ j, v j ∉ K) (hx : x ∈ K) (nd : [a,b,c,d].Nodup) : [v a,v b,v c,v d,x].Nodup := by
  change (([a,b,c,d].map v) ++ [x]).Nodup
  refine List.nodup_append'.2 ⟨nd.map inj,by simp,?_⟩
  intro y hy inside
  obtain ⟨j,_,eq⟩ := List.mem_map.1 hy
  exact ring j (eq.symm ▸ (List.mem_singleton.1 inside).symm ▸ hx)

/-- The two incoming arm contacts cannot share the same site. -/
theorem distinct_sinks (H : OppositeRuns G K v p) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (pent : PentagonBlocks G) : p 1 ≠ p 4 := by
  intro eq
  have vs := (H.outside ctx d clean).1
  have rays := H.rays clean
  have path : PentPath G (v 4) (v 3) (v 2) (v 1) (p 4) :=
    ⟨append_site H.injective vs H.second.leftIn (by decide),Nb.of_mem' (H.forward 3),
      Nb.of_mem' (H.forward 2),Nb.of_mem' (H.forward 1),eq ▸ Nb.of_mem rays.1⟩
  have block := pent _ _ _ _ _ path (Nb.of_mem rays.2.2.1) (Or.inr ⟨H.forward 3,rays.2.2.1⟩)
    (Or.inr ⟨H.forward 1,H.forward 2⟩) (v 5) (Nb.of_mem (H.forward 4))
    (fun e => vs 5 (e.symm ▸ H.second.leftIn)) (H.injective.ne (by decide))
  have star : Star G (v 5) (v 4) (v 0) (p 5) := H.star 5
  exact (star.not_blocks_iff ctx.oriented).2 ⟨true,sarc_true.2 (H.forward 5),sarc_false.2 rays.2.2.2⟩ block

/-- The two outgoing contacts cannot share the same site either. -/
theorem distinct_sources (H : OppositeRuns G K v p) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (pent : PentagonBlocks G) : p 2 ≠ p 5 :=
  H.reversed.distinct_sinks ctx.reversed (subcubic_rev.2 d) clean.reversed pent.reversed

/-- All four site names are distinct, independently of their order along the path. -/
theorem sites_distinct (H : OppositeRuns G K v p) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (girth : Girth5 G) (pent : PentagonBlocks G) : [p 1,p 2,p 4,p 5].Nodup := by
  have three := H.first.at_least_three ctx.tree ctx.oriented girth
  have ray := H.rays clean
  have a := H.first.different_sites girth
  have b := H.second.different_sites girth
  have c := H.distinct_sinks ctx d clean pent
  have e := H.distinct_sources ctx d clean pent
  have f : p 1 ≠ p 5 := by
    intro eq
    have same := ctx.tree.arm_sign ctx.oriented (by omega) H.first.leftIn H.first.leftOut H.second.rightOut
      (sarc_false.2 ray.1) (eq.symm ▸ sarc_true.2 ray.2.2.2)
    contradiction
  have g : p 2 ≠ p 4 := by
    intro eq
    have same := ctx.tree.arm_sign ctx.oriented (by omega) H.first.rightIn H.first.rightOut H.second.leftOut
      (sarc_true.2 ray.2.1) (eq.symm ▸ sarc_false.2 ray.2.2.1)
    contradiction
  simp [a,b,c,e,f,g]

/-- Distance one between the first sink and the second source gives a forbidden pentagon. -/
theorem gap (H : OppositeRuns G K v p) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (girth : Girth5 G) (pent : PentagonBlocks G) : ¬ Nb G (p 1) (p 5) := by
  intro near
  have vs := (H.outside ctx d clean).1
  have ray := H.rays clean
  have nd := H.sites_distinct ctx d clean girth pent
  have apart : p 1 ≠ p 5 := fun eq => (List.nodup_cons.1 nd).1 (by simp [eq])
  have diff (i : Fin 6) {z : ℕ} (hz : z ∈ K) : v i ≠ z := fun eq => vs i (eq.symm ▸ hz)
  have path : PentPath G (v 1) (v 0) (v 5) (p 5) (p 1) := by
    refine ⟨?_,Nb.of_mem' (H.forward 0),Nb.of_mem' (H.forward 5),Nb.of_mem' ray.2.2.2,near.symm⟩
    simp [H.injective.eq_iff,diff _ H.first.leftIn,diff _ H.second.rightIn,apart.symm]
  have block := pent _ _ _ _ _ path (Nb.of_mem ray.1) (Or.inr ⟨H.forward 0,ray.1⟩)
    (Or.inr ⟨ray.2.2.2,H.forward 5⟩) (v 2) (Nb.of_mem (H.forward 1))
    (diff _ H.first.leftIn) (H.injective.ne (by decide))
  have star : Star G (v 2) (v 1) (v 3) (p 2) := H.star 2
  exact (star.not_blocks_iff ctx.oriented).2 ⟨true,sarc_true.2 (H.forward 2),sarc_false.2 ray.2.1⟩ block

theorem run_gap {x a b y : ℕ} (R : ArmRun G K x a b y) (girth : Girth5 G) : ¬ Nb G x y :=
  fun edge => girth.four x a b y (fun eq => R.rightOut (eq ▸ R.leftIn))
    (fun eq => R.leftOut (eq.symm ▸ R.rightIn)) R.left.symm (Nb.of_mem R.middle) R.right edge.symm

end OppositeRuns
end Seven
