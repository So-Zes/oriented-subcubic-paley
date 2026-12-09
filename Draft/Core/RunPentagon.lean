module

public import Draft.Core.RunRoute
public import Draft.Core.PentagonThrough

@[expose] public section

/-!
# The short good run ending at a mixed leaf

When the tree route has only one interior vertex, the right mixed leaf
and the left arm are nonadjacent through vertices on its pentagon. The
third neighbour of the leaf must block it by Lemma 7.3, yet is outside
the source component.
-/

namespace Seven

/-- Case (a′) of Lemma 10.3. The left site may have either pure status. -/
theorem ArmRun.no_terminal_mixed {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {u a b v p n : ℕ}
    (run : ArmRun G K u a b v) (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (girth : Girth5 G) (pent : PentagonBlocks G)
    (tree : ClosedBlockingTree G K) (route : TreeRoute G K [u,p,v]) (ua : (u,a) ∈ G)
    (mixed : ¬ Pure G v) : False := by
  have o := failure.graph.oriented
  have cubic := failure.graph.cubic
  have edges := List.isChain_cons_cons.1 route.chain
  have next := (List.isChain_cons_cons.1 edges.2).1
  have vp := next.2.2.2
  have pin := next.1
  have ab : Nb G a b := Or.inl run.middle
  have bp : b ≠ p := fun eq => run.rightOut (eq.symm ▸ pin)
  obtain ⟨t, star⟩ := exists_star₂ o (cubic v next.2.2.1.nb.right_mem) vp.nb run.right.symm bp.symm
  have tout : t ∉ K := by
    intro ht
    have vt := (failure.induced_tree theoremS ends girth tree (run.at_least_three tree o girth)
      run.rightIn ht star.nb₃).1
    exact star.ac (blocks_unique o (cubic v vp.nb.left_mem) mixed vp vt)
  obtain ⟨s, sp⟩ := nb_iff_sarc.1 vp.nb
  have sb := vp.other_sign mixed sp bp run.right.symm
  have through : ThroughAt G p v b := by
    cases s with
    | false => exact Or.inl ⟨sarc_false.1 sp, sarc_true.1 sb⟩
    | true => exact Or.inr ⟨sarc_false.1 sb, sarc_true.1 sp⟩
  have base : PentPath G v b a u p := by
    refine ⟨?_, run.right.symm, ab.symm, run.left, edges.1.2.2.1.nb⟩
    have dist := route.distinct
    have ain := run.leftOut
    have bin := run.rightOut
    have au := run.leftIn
    have av := run.rightIn
    have a_b := o.ne_of_nb ab
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at dist ⊢
    grind
  have block := pent v b a u p base vp.nb through (Or.inr ⟨ua, run.middle⟩) t
    star.nb₃ star.ac.symm star.bc.symm
  exact tree.exterior_smooth tout run.rightIn block

end Seven
