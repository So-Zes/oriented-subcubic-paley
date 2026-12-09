module

public import Draft.Core.TreeExtension

@[expose] public section

/-!
# The path case of the leg selection

A longest simple path starts and ends at leaves. If the tree has no branch,
these two leaves and the degree-two interior vertices already form a set
closed under every internal edge.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ}

/-- Every word of at least two sites has two endpoints and a list of interior sites. -/
theorem route_endpoints {nodes : List ℕ} (size : 2 ≤ nodes.length) :
    ∃ u v mid, nodes = u :: (mid ++ [v]) := by
  cases nodes with
  | nil => simp at size
  | cons u rest =>
    obtain ⟨mid, v, split⟩ := (List.eq_nil_or_concat' rest).resolve_left (by rintro rfl; simp at size)
    exact ⟨u,v,mid,by rw [split]⟩

theorem triple_at_site {u v z : ℕ} {mid : List ℕ} (hz : z ∈ mid) :
    ∃ a b, [a,z,b] <:+: u :: (mid ++ [v]) := by
  obtain ⟨pre, suf, split⟩ := List.append_of_mem hz
  obtain ⟨front, a, ending⟩ := (List.eq_nil_or_concat' (u :: pre)).resolve_left (by simp)
  have full : u :: (mid ++ [v]) = (u :: pre) ++ z :: (suf ++ [v]) := by simp [split, List.append_assoc]
  cases beg : suf ++ [v] with
  | nil => simp at beg
  | cons b tail =>
    exact ⟨a,b,front,tail,by rw [full, ending, beg]; simp [List.append_assoc]⟩

theorem TreeRoute.leaf_at_start {u v : ℕ} {tail : List ℕ} (ctx : TreeContext G K)
    (route : TreeRoute G K (u :: v :: tail))
    (long : ∀ l, TreeRoute G K l → l.length ≤ (u :: v :: tail).length) : TreeLeaf G K u := by
  refine ⟨v, route.inside _ (by simp), (List.isChain_cons_cons.1 route.chain).1.2.2.1.nb, ?_⟩
  intro w hw uw
  by_contra ne
  have bound := long _ (ctx.extend route hw uw ne)
  simp at bound

theorem TreeRoute.leaf_neighbour_mem {u v w : ℕ} {mid : List ℕ}
    (route : TreeRoute G K (u :: (mid ++ [v]))) (leaf : TreeLeaf G K u)
    (hw : w ∈ K) (uw : Nb G u w) : w ∈ u :: (mid ++ [v]) := by
  obtain ⟨x, _, _, one⟩ := leaf
  cases mid with
  | nil =>
    have edge := (List.isChain_cons_cons.1 route.chain).1
    have eq := (one w hw uw).trans (one v edge.2.1 edge.2.2.1.nb).symm
    simp [eq]
  | cons p ps =>
    have edge := (List.isChain_cons_cons.1 route.chain).1
    have eq := (one w hw uw).trans (one p edge.2.1 edge.2.2.1.nb).symm
    simp [eq]

theorem TreeRoute.interior_neighbour {nodes : List ℕ} {a x b w : ℕ}
    (ctx : TreeContext G K) (route : TreeRoute G K nodes) (triple : [a,x,b] <:+: nodes)
    (regular : ¬ TreeBranch G K x) (hw : w ∈ K) (xw : Nb G x w) : w = a ∨ w = b := by
  have short := ctx.infix route triple
  have left := (List.isChain_cons_cons.1 short.chain).1
  have right := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 short.chain).2).1
  have ne : a ≠ b := fun e => (List.nodup_cons.1 short.distinct).1 (by simp [e])
  obtain ⟨t, star⟩ := exists_star₂ ctx.oriented (ctx.cubic x xw.left_mem)
    left.2.2.1.nb.symm right.2.2.1.nb ne
  rcases (star.nb w).1 xw with at_a | at_b | at_t
  · exact Or.inl at_a
  · exact Or.inr at_b
  · exact False.elim (regular ⟨a,left.1,b,right.2.1,t,at_t ▸ hw,star⟩)

/-- The branch-free path between leaf endpoints exhausts the component. -/
theorem TreeRoute.spanning {u v : ℕ} {mid : List ℕ} (ctx : TreeContext G K)
    (route : TreeRoute G K (u :: (mid ++ [v]))) (left : TreeLeaf G K u) (right : TreeLeaf G K v)
    (regular : ∀ x ∈ mid, ¬ TreeBranch G K x) : K = (u :: (mid ++ [v])).toFinset := by
  have back : TreeRoute G K (v :: (mid.reverse ++ [u])) := by simpa using route.reverse
  have full := ctx.tree.source.propagate (route.inside u (by simp)) (fun x => x ∈ u :: (mid ++ [v]))
    (by simp) (fun {x y} step hx => by
      rcases List.mem_cons.1 hx with rfl | inner
      · exact route.leaf_neighbour_mem left step.2.1 step.2.2.nb
      rcases List.mem_append.1 inner with inside | final
      · obtain ⟨a,b,triple⟩ := triple_at_site (u := u) (v := v) inside
        rcases route.interior_neighbour ctx triple (regular x inside) step.2.1 step.2.2.nb with eq | eq
        · exact triple.subset (by simp [eq])
        · exact triple.subset (by simp [eq])
      · have at_v := List.mem_singleton.1 final
        subst x
        have inside := back.leaf_neighbour_mem right step.2.1 step.2.2.nb
        have rev : y ∈ (u :: (mid ++ [v])).reverse := by simpa using inside
        exact List.mem_reverse.1 rev)
  ext x
  simp only [List.mem_toFinset]
  exact ⟨full x, route.inside x⟩

/-- If the connected tree has no branch, it is a spanning leaf-to-leaf route. -/
theorem TreeContext.path_case (ctx : TreeContext G K) (many : 1 < K.card)
    (regular : ∀ x ∈ K, ¬ TreeBranch G K x) :
    ∃ u v mid, TreeRoute G K (u :: (mid ++ [v])) ∧ TreeLeaf G K u ∧ TreeLeaf G K v ∧
      K = (u :: (mid ++ [v])).toFinset := by
  obtain ⟨a, ha⟩ := ctx.tree.source.nonempty
  obtain ⟨b,hb,ab⟩ := ctx.tree.source.outgoing many ha
  have seed := ctx.edge ha hb ab.nb
  obtain ⟨l,route,longest⟩ := TreeRoute.longest id (TreeRoute G K) (fun _ h => h) ⟨[a,b], seed⟩
  have large : 2 ≤ l.length := longest _ seed
  obtain ⟨u,v,mid,form⟩ := route_endpoints large
  subst l
  have back : TreeRoute G K (v :: (mid.reverse ++ [u])) := by simpa using route.reverse
  have leaf {x y : ℕ} {inner : List ℕ} (r : TreeRoute G K (x :: (inner ++ [y])))
      (bound : ∀ l, TreeRoute G K l → l.length ≤ (x :: (inner ++ [y])).length) : TreeLeaf G K x := by
    cases inner with
    | nil => exact r.leaf_at_start ctx bound
    | cons p ps => exact r.leaf_at_start ctx bound
  have first := leaf route longest
  have last := leaf back (fun l h => by simpa using longest l h)
  exact ⟨u,v,mid,route,first,last,route.spanning ctx first last
    (fun x hx => regular x (route.inside x (by simp [hx])))⟩

end Seven
