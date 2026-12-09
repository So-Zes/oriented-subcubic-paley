module

public import Draft.Core.TreeLegs
public import Draft.Core.RunGeometry

@[expose] public section

/-!
# The arm incidences at the leaves and interior sites of two legs

Arms are indexed by their physical vertex, including arms touching both
leaves. Each ordinary interior site has one arm and each leaf has two.
The exceptional third neighbour is the retained tree vertex at the branch.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ} {u v : ℕ} {mid nodes : List ℕ}

/-- The exterior vertices touching at least one listed site. -/
def legArms (G : Finset (ℕ × ℕ)) (K : Finset ℕ) (nodes : List ℕ) : Finset ℕ :=
  (nodes.toFinset.biUnion (nbs G)) \ K

theorem mem_legArms {a : ℕ} : a ∈ legArms G K nodes ↔ a ∉ K ∧ ∃ z ∈ nodes, Nb G a z := by
  simp only [legArms, Finset.mem_sdiff, Finset.mem_biUnion, List.mem_toFinset, mem_nbs]
  exact ⟨fun ⟨⟨z,hz,za⟩,out⟩ => ⟨out,z,hz,za.symm⟩, fun ⟨out,z,hz,az⟩ => ⟨⟨z,hz,az.symm⟩,out⟩⟩

theorem TreeRoute.outer_of_arm (route : TreeRoute G K nodes) {a : ℕ} (ha : a ∈ legArms G K nodes) :
    OuterAt G K a := by
  obtain ⟨out,z,hz,az⟩ := mem_legArms.1 ha
  exact ⟨out,z,route.inside z hz,az⟩

/-- A leaf with its path neighbour has two distinct physical arms. -/
theorem TreeLeaf.star {site p : ℕ} (leaf : TreeLeaf G K site) (ctx : TreeContext G K)
    (visible : site ∈ nodes) (hp : p ∈ K) (sp : Nb G site p) :
    ∃ a b, Star G site p a b ∧ a ∈ legArms G K nodes ∧ b ∈ legArms G K nodes := by
  obtain ⟨a,b,star⟩ := exists_star₁ ctx.oriented (ctx.cubic site sp.left_mem) sp
  obtain ⟨_,_,_,only⟩ := leaf
  exact ⟨a,b,star,mem_legArms.2 ⟨fun ha => star.ab ((only p hp sp).trans (only a ha star.nb₂).symm),
    site,visible,star.nb₂.symm⟩, mem_legArms.2 ⟨fun hb => star.ac ((only p hp sp).trans (only b hb star.nb₃).symm),
    site,visible,star.nb₃.symm⟩⟩

/-- Exact identity of the third neighbour at every interior site. -/
theorem TreeLegs.site_star {choice : Option (ℕ × ℕ)} {i z j : ℕ}
    (legs : TreeLegs G K u v mid choice) (ctx : TreeContext G K) (hz : z ∈ mid)
    (triple : [i,z,j] <:+: u :: (mid ++ [v])) :
    ∃ a, Star G z i j a ∧ match choice with
    | none => a ∈ legArms G K (u :: (mid ++ [v]))
    | some (b,p) => if z = b then a = p else a ∈ legArms G K (u :: (mid ++ [v])) := by
  have steps := ctx.infix legs.route triple
  have left := (List.isChain_cons_cons.1 steps.chain).1
  have right := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 steps.chain).2).1
  have ne : i ≠ j := fun e => (List.nodup_cons.1 steps.distinct).1 (by simp [e])
  obtain ⟨a,star⟩ := exists_star₂ ctx.oriented (ctx.cubic z left.2.2.1.nb.right_mem)
    left.2.2.1.nb.symm right.2.2.1.nb ne
  have regular (nb : ¬ TreeBranch G K z) : a ∈ legArms G K (u :: (mid ++ [v])) :=
    mem_legArms.2 ⟨fun ha => nb ⟨i,left.1,j,right.2.1,a,ha,star⟩, z,by simp [hz],star.nb₃.symm⟩
  refine ⟨a,star,?_⟩
  cases choice with
  | none => exact regular (legs.shape.2 z hz)
  | some pair =>
    rcases pair with ⟨b,p⟩
    obtain ⟨_,_,out,bp,_,_,away⟩ := legs.shape
    by_cases eq : z = b
    · subst b
      simp only [ite_true]
      rcases (star.nb p).1 bp with hit | hit | hit
      · exact False.elim (out (hit ▸ triple.subset (by simp)))
      · exact False.elim (out (hit ▸ triple.subset (by simp)))
      · exact hit.symm
    · simpa only [ite_eq_right eq] using regular (away z hz eq)

/-- If an arm touches two different path sites, these are precisely the two leaves. -/
theorem TreeLegs.shared_at_endpoints {n a x y : ℕ} {choice : Option (ℕ × ℕ)}
    (legs : TreeLegs G K u v mid choice) (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (girth : Girth5 G) (tree : ClosedBlockingTree G K)
    (ha : a ∉ K) (hx : x ∈ u :: (mid ++ [v])) (hy : y ∈ u :: (mid ++ [v])) (xy : x ≠ y)
    (ax : Nb G a x) (ay : Nb G a y) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  obtain ⟨mx,my,_,_⟩ := failure.double_arm theoremS ends girth tree ha
    (legs.route.inside _ hx) (legs.route.inside _ hy) xy ax ay
  have at_x := legs.route.pure_or_endpoint failure.graph.oriented failure.graph.cubic hx
  have at_y := legs.route.pure_or_endpoint failure.graph.oriented failure.graph.cubic hy
  grind

/-- Two arms cannot both join the same different leaves. -/
theorem shared_arm_unique {a b x y : ℕ} (girth : Girth5 G) (xy : x ≠ y)
    (ax : Nb G a x) (ay : Nb G a y) (bx : Nb G b x) (by' : Nb G b y) : a = b := by
  by_contra ne
  exact girth.four x a y b xy ne ax.symm ay by'.symm bx

end Seven
