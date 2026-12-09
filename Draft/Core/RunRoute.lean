module

public import Draft.Core.RouteGeometry
public import Draft.Core.RunGeometry

@[expose] public section

/-!
# The cycle through two adjacent arms and their tree route

The two sites are not adjacent, so the route has a first interior vertex.
An arm cannot also touch one of the pure interior vertices. This puts the
outer neighbours of both arms and the third neighbours of interior sites
outside the whole cycle.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {u a b v : ℕ} {n : ℕ}

/-- The vertices deleted in the good-run reduction. -/
def runCycle (a b : ℕ) (nodes : List ℕ) : Finset ℕ := insert a (insert b nodes.toFinset)

namespace ArmRun

theorem separated_sites (run : ArmRun G K u a b v) (girth : Girth5 G) : ¬ Nb G u v :=
  fun uv => girth.four u a b v (fun e => run.rightOut (e ▸ run.leftIn))
    (fun e => run.leftOut (e.symm ▸ run.rightIn)) run.left.symm (Or.inl run.middle) run.right uv.symm

theorem at_least_three (run : ArmRun G K u a b v) (tree : ClosedBlockingTree G K)
    (o : Oriented G) (girth : Girth5 G) : 3 ≤ K.card := by
  have uv := run.different_sites girth
  have many : 1 < K.card := Finset.one_lt_card.2 ⟨u, run.leftIn, v, run.rightIn, uv⟩
  obtain ⟨x,hx,ux⟩ := tree.source.outgoing many run.leftIn
  have uv' := run.separated_sites girth
  exact Finset.two_lt_card.2 ⟨u, run.leftIn, v, run.rightIn, x, hx, uv, o.ne_of_nb ux.nb,
    fun eq => uv' (eq.symm ▸ ux.nb)⟩

theorem tree_route (run : ArmRun G K u a b v) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (tree : ClosedBlockingTree G K) : ∃ p tail, TreeRoute G K (u :: p :: (tail ++ [v])) := by
  obtain ⟨mid, route⟩ := failure.tree_route theoremS ends girth tree
    (run.at_least_three tree failure.graph.oriented girth) run.leftIn run.rightIn (run.different_sites girth)
  cases mid with
  | nil => exact False.elim (run.separated_sites girth (List.isChain_cons_cons.1 route.chain).1.2.2.1.nb)
  | cons p tail => exact ⟨p, tail, route⟩

/-- Each of the two arms touches the route only at its own site, including
when the arm touches a second leaf elsewhere in the tree. -/
theorem unique_on_route (run : ArmRun G K u a b v) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (tree : ClosedBlockingTree G K) {mid : List ℕ} (route : TreeRoute G K (u :: (mid ++ [v]))) :
    (∀ z ∈ u :: (mid ++ [v]), Nb G a z → z = u) ∧
      ∀ z ∈ u :: (mid ++ [v]), Nb G b z → z = v := by
  have out := fun z hz => route.pure_or_endpoint failure.graph.oriented failure.graph.cubic (z := z) hz
  have ab : Nb G a b := Or.inl run.middle
  constructor
  · intro z hz az
    rcases out z hz with rfl | rfl | pure
    · rfl
    · exact False.elim (girth.three a b _ ab run.right az)
    · exact (failure.arm_at_pure theoremS ends girth tree.source (route.inside z hz) run.leftOut
        pure az.symm run.leftIn run.left).symm
  · intro z hz bz
    rcases out z hz with rfl | rfl | pure
    · exact False.elim (girth.three b a _ ab.symm run.left bz)
    · rfl
    · exact (failure.arm_at_pure theoremS ends girth tree.source (route.inside z hz) run.rightOut
        pure bz.symm run.rightIn run.right).symm

/-- Both endpoints of the first request survive the deletion. -/
theorem exit_ports (run : ArmRun G K u a b v) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (tree : ClosedBlockingTree G K) {mid : List ℕ} (route : TreeRoute G K (u :: (mid ++ [v])))
    {q r : ℕ} (sa : Star G a u b q) (sb : Star G b v a r) :
    q ∉ runCycle a b (u :: (mid ++ [v])) ∧ r ∉ runCycle a b (u :: (mid ++ [v])) := by
  obtain ⟨left, right⟩ := run.unique_on_route failure theoremS ends girth tree route
  refine ⟨?_, ?_⟩ <;> simp only [runCycle, Finset.mem_insert, List.mem_toFinset, not_or]
  · exact ⟨(failure.graph.oriented.ne_of_nb sa.nb₃).symm, sa.bc.symm,
      fun hq => sa.ac (left _ hq sa.nb₃).symm⟩
  · exact ⟨sb.bc.symm, (failure.graph.oriented.ne_of_nb sb.nb₃).symm,
      fun hr => sb.ac (right _ hr sb.nb₃).symm⟩

/-- Every third neighbour at a proper interior site of the route lies outside
the run cycle. -/
theorem middle_port (run : ArmRun G K u a b v) (failure : CoreFailure n G)
    (theoremS : Stmt.ObstructionTheorem) (ends : ShortAfterErase) (girth : Girth5 G)
    (tree : ClosedBlockingTree G K) {mid : List ℕ} (route : TreeRoute G K (u :: (mid ++ [v])))
    {i j k t : ℕ} (triple : [i,j,k] <:+: (u :: (mid ++ [v]))) (ju : j ≠ u) (jv : j ≠ v)
    (star : Star G j i k t) : t ∉ runCycle a b (u :: (mid ++ [v])) := by
  obtain ⟨left, right⟩ := run.unique_on_route failure theoremS ends girth tree route
  have mark : j ∈ u :: (mid ++ [v]) := triple.subset (by simp)
  simp only [runCycle, Finset.mem_insert, List.mem_toFinset, not_or]
  exact ⟨fun eq => ju (left j mark (eq ▸ star.nb₃.symm)),
    fun eq => jv (right j mark (eq ▸ star.nb₃.symm)), route.third_exterior triple star⟩

/-- The third neighbour of the starting site is also in the exterior. -/
theorem first_port (run : ArmRun G K u a b v) (girth : Girth5 G) {p t : ℕ} {tail : List ℕ}
    (route : TreeRoute G K (u :: p :: tail)) (star : Star G u a p t) :
    t ∉ runCycle a b (u :: p :: tail) := by
  simp only [runCycle, Finset.mem_insert, List.mem_toFinset, not_or]
  exact ⟨star.ac.symm, fun eq => girth.three u a b run.left.symm (Or.inl run.middle) (eq ▸ star.nb₃),
    fun ht => star.bc (route.head_neighbour ht star.nb₃).symm⟩

end ArmRun
end Seven
