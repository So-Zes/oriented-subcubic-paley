module

public import Draft.Core.TreeExtension
public import Draft.Core.RunGeometry
public import Draft.Core.PentagonThrough
public import Draft.Parts.Arcs.Transport

@[expose] public section

/-!
# Reversing all arcs of a blocking tree

The vertex set, route and blocking relations are preserved. A physical
run reverses its two arms and its two sites.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {n u a b v : ℕ}

theorem CoreFailure.reversed (failure : CoreFailure n G) : CoreFailure n (rev G) :=
  ⟨failure.ten,failure.smaller,failure.graph.rev,by simpa using failure.order,fun h => failure.bad (maps_rev.1 h)⟩

theorem ClosedBlockingTree.reversed (tree : ClosedBlockingTree G K) : ClosedBlockingTree (rev G) K := by
  have same : Blocks (rev G) = Blocks G := funext fun _ => funext fun _ => propext blocks_rev
  exact ⟨by rw [same]; exact tree.source, by rw [same]; exact tree.reciprocal,
    by rw [same]; exact tree.acyclic⟩

theorem PentagonBlocks.reversed (h : PentagonBlocks G) : PentagonBlocks (rev G) := by
  have through (x a y : ℕ) : ThroughAt (rev G) x a y ↔ ThroughAt G x a y := by
    simp only [ThroughAt, mem_rev']
    tauto
  intro x a b c y path ne fx fb p np py pa
  exact blocks_rev.2 (h x a b c y (by simpa [PentPath] using path) (nb_rev.1 ne)
    ((through ..).1 fx) ((through ..).1 fb) p (nb_rev.1 np) py pa)

theorem NoSharedPentagon.reversed (h : NoSharedPentagon G) : NoSharedPentagon (rev G) := by
  simpa only [NoSharedPentagon,PentPath,nb_rev] using h

theorem TreeContext.reversed (ctx : TreeContext G K) : TreeContext (rev G) K := by
  refine ⟨oriented_rev.2 ctx.oriented,?_,ctx.tree.reversed,?_⟩
  · simpa only [supp_rev,deg_rev] using ctx.cubic
  · intro x y hx hy xy
    obtain ⟨f,b⟩ := ctx.induced hx hy (nb_rev.1 xy)
    exact ⟨blocks_rev.2 f,blocks_rev.2 b⟩

theorem ArmRun.reversed (run : ArmRun G K u a b v) : ArmRun (rev G) K v b a u :=
  ⟨run.rightIn,run.leftIn,run.rightOut,run.leftOut,nb_rev.2 run.right,mem_rev'.2 run.middle,nb_rev.2 run.left⟩

theorem NoGoodRun.reversed (clean : NoGoodRun G K) : NoGoodRun (rev G) K := by
  intro x c e y run
  have back : ArmRun G K y e c x := ⟨run.rightIn,run.leftIn,run.rightOut,run.leftOut,nb_rev.1 run.right,
    mem_rev'.1 run.middle,nb_rev.1 run.left⟩
  obtain ⟨left,right⟩ := clean back
  exact ⟨fun h => right (mem_rev'.1 h),fun h => left (mem_rev'.1 h)⟩

theorem TreeRoute.graph_rev {nodes : List ℕ} (route : TreeRoute G K nodes) : TreeRoute (rev G) K nodes := by
  refine ⟨route.distinct,route.inside,?_,fun _ _ hu hv h => route.chordless hu hv (nb_rev.1 h)⟩
  exact route.chain.imp (fun _ _ edge => ⟨edge.1,edge.2.1,blocks_rev.2 edge.2.2.1,blocks_rev.2 edge.2.2.2⟩)

end Seven
