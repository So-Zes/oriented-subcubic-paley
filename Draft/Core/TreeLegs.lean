module

public import Draft.Core.BranchBase

@[expose] public section

/-!
# Leaf-to-leaf legs of a closed blocking tree

Continue from a longest branch path along each of the two free edges. The
second continuation keeps two tails simultaneously: one through the first
leg and one through the original branch path. Hence every vertex away from
the central branch has tree degree at most two.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ}

/-- Data for the path in §11, including the retained neighbour of the branch. -/
structure TreeLegs (G : Finset (ℕ × ℕ)) (K : Finset ℕ) (u v : ℕ) (mid : List ℕ)
    (branch : Option (ℕ × ℕ)) : Prop where
  route : TreeRoute G K (u :: (mid ++ [v]))
  left : TreeLeaf G K u
  right : TreeLeaf G K v
  shape : match branch with
    | none => K = (u :: (mid ++ [v])).toFinset ∧ ∀ z ∈ mid, ¬ TreeBranch G K z
    | some (b,p) => b ∈ mid ∧ p ∈ K ∧ p ∉ u :: (mid ++ [v]) ∧ Nb G b p ∧
        TreeBranch G K b ∧ (TreeLeaf G K p → K.card = 4) ∧
        ∀ z ∈ mid, z ≠ b → ¬ TreeBranch G K z

private theorem same_head (pre : List ℕ) (u : ℕ) (s t : List ℕ) :
    (pre ++ u :: s).head? = (pre ++ u :: t).head? := by cases pre <;> rfl

/-- The two free legs at the extremal branch have no other branch in them. -/
theorem BranchBase.legs {b p : ℕ} {tail : List ℕ} (base : BranchBase G K b p tail)
    (ctx : TreeContext G K) : ∃ u v mid, TreeLegs G K u v mid (some (b,p)) := by
  have bp := (List.isChain_cons_cons.1 base.route.chain).1
  obtain ⟨x,hx,y,hy,star⟩ := base.branch.with_first bp.2.2.1.nb
  have first := ctx.extend base.route hx star.nb₂ star.ab.symm
  obtain ⟨l,v,lhead,leaf_v,left,_⟩ := ctx.extend_two first first
  have cut : (l ++ [x,b]) <:+: l ++ x :: b :: p :: tail := ⟨[], p :: tail, by simp⟩
  have back : TreeRoute G K (b :: x :: l.reverse) := by simpa using (ctx.infix left cut).reverse
  have second := ctx.extend base.route hy star.nb₃ star.ac.symm
  have joined := ctx.extend back hy star.nb₃ star.bc.symm
  obtain ⟨r,u,rhead,leaf_u,right,both⟩ := ctx.extend_two second joined
  let nodes := r ++ y :: b :: x :: l.reverse
  have route : TreeRoute G K nodes := both
  have size : 2 ≤ nodes.length := by simp [nodes]; omega
  obtain ⟨s,t,mid,form⟩ := route_endpoints size
  have start : nodes.head? = some u := (same_head r y _ _).trans rhead
  have finish : nodes.getLast? = some v := by
    rw [List.getLast?_eq_head?_reverse]
    simp only [nodes, List.reverse_append, List.reverse_cons, List.reverse_reverse, List.append_assoc,
      List.singleton_append]
    exact (same_head l x _ _).trans lhead
  have eqs : s = u := by simpa [form] using start
  have eqt : t = v := by
    rw [form] at finish
    exact Option.some.inj ((List.getLast?_concat (l := s :: mid) (a := t)).symm.trans finish)
  subst s t
  have triple : [y,b,x] <:+: nodes := ⟨r,l.reverse,by simp [nodes]⟩
  have missing := route.third_exterior triple star.rot.swap₁
  have bu : b ≠ u := fun e => base.branch.not_leaf (e ▸ leaf_u)
  have bv : b ≠ v := fun e => base.branch.not_leaf (e ▸ leaf_v)
  have bm := triple.subset (show b ∈ [y,b,x] by simp)
  have internal : b ∈ mid := by
    rw [form] at bm
    simpa [bu,bv] using bm
  refine ⟨u,v,mid,⟨form ▸ route,leaf_u,leaf_v,internal,bp.2.1,form ▸ missing,
    bp.2.2.1.nb,base.branch,base.claw ctx,?_⟩⟩
  intro z hz zb
  have visible : z ∈ nodes := by rw [form]; simp [hz]
  have classify : z ∈ (r ++ [y]) ∨ z ∈ (l ++ [x]) := by
    simpa [nodes, List.mem_append, List.mem_cons, List.mem_reverse, zb, or_assoc,
      or_left_comm, or_comm] using visible
  rcases classify with rz | lz
  · exact base.regular ctx (pre := r ++ [y]) (by simpa using right) rz
  · exact base.regular ctx (pre := l ++ [x]) (by simpa using left) lz

/-- Every nonsingleton closed tree has the path and branch data used in the reductions. -/
theorem TreeContext.legs (ctx : TreeContext G K) (many : 1 < K.card) :
    ∃ u v mid branch, TreeLegs G K u v mid branch := by
  classical
  by_cases split : ∃ b ∈ K, TreeBranch G K b
  · obtain ⟨w,hw,br⟩ := split
    obtain ⟨b,p,tail,base⟩ := ctx.branch_base hw br
    obtain ⟨u,v,mid,data⟩ := base.legs ctx
    exact ⟨u,v,mid,some (b,p),data⟩
  · have regular : ∀ w ∈ K, ¬ TreeBranch G K w := fun w hw br => split ⟨w,hw,br⟩
    obtain ⟨u,v,mid,route,left,right,all⟩ := ctx.path_case many regular
    exact ⟨u,v,mid,none,route,left,right,all,fun z hz => regular z (route.inside z (by simp [hz]))⟩

end Seven
