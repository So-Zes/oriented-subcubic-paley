module

public import Draft.Core.TreePathShape

@[expose] public section

/-!
# A longest path starting at any branch

Extending such a path past its first vertex encounters no further branch.
If its first neighbour is a leaf, every vertex of the tree lies in the
closed neighbourhood of the starting branch.
-/

namespace Seven

variable {G : Finset (ℕ × ℕ)} {K : Finset ℕ}

/-- A path beginning at a branch, longest among all paths of that kind. -/
structure BranchBase (G : Finset (ℕ × ℕ)) (K : Finset ℕ) (b p : ℕ) (tail : List ℕ) : Prop where
  route : TreeRoute G K (b :: p :: tail)
  branch : TreeBranch G K b
  longest : ∀ {z} {rest : List ℕ}, TreeRoute G K (z :: rest) → TreeBranch G K z →
    (z :: rest).length ≤ (b :: p :: tail).length

theorem TreeBranch.with_first {b p : ℕ} (br : TreeBranch G K b) (bp : Nb G b p) :
    ∃ x ∈ K, ∃ y ∈ K, Star G b p x y := by
  obtain ⟨x,hx,y,hy,z,hz,star⟩ := br
  rcases (star.nb p).1 bp with rfl | rfl | rfl
  · exact ⟨y,hy,z,hz,star⟩
  · exact ⟨z,hz,x,hx,star.rot⟩
  · exact ⟨x,hx,y,hy,star.rot.rot⟩

theorem TreeBranch.not_leaf {b : ℕ} (branch : TreeBranch G K b) : ¬ TreeLeaf G K b := by
  obtain ⟨a,ha,c,hc,_,_,star⟩ := branch
  rintro ⟨_,_,_,only⟩
  exact star.ab ((only a ha star.nb₁).trans (only c hc star.nb₂).symm)

theorem TreeContext.branch_base (ctx : TreeContext G K) {w : ℕ} (hw : w ∈ K)
    (br : TreeBranch G K w) : ∃ b p tail, BranchBase G K b p tail := by
  let ok := fun l : List ℕ => TreeRoute G K l ∧ ∃ z tail, l = z :: tail ∧ TreeBranch G K z
  obtain ⟨x,hx,_,_,_,_,star⟩ := (show TreeBranch G K w from br)
  have seed : ok [w,x] := ⟨ctx.edge hw hx star.nb₁, w,[x],rfl,br⟩
  obtain ⟨l, ⟨route,b,rest,form,branch⟩, longest⟩ :=
    TreeRoute.longest id ok (fun _ h => h.1) ⟨[w,x],seed⟩
  subst l
  cases rest with
  | nil =>
    have no : 2 ≤ [b].length := longest _ seed
    simp at no
  | cons p tail =>
    exact ⟨b,p,tail,route,branch,fun {z} {r} h hz => longest _ ⟨h,z,r,rfl,hz⟩⟩

/-- A continuation away from the selected branch contains no branch of its own. -/
theorem BranchBase.regular {b p z : ℕ} {tail pre : List ℕ} (base : BranchBase G K b p tail)
    (ctx : TreeContext G K) (route : TreeRoute G K (pre ++ b :: p :: tail))
    (hz : z ∈ pre) : ¬ TreeBranch G K z := by
  intro branch
  obtain ⟨front, rest, split⟩ := List.append_of_mem hz
  have sub : z :: (rest ++ b :: p :: tail) <:+: pre ++ b :: p :: tail :=
    ⟨front,[],by simp [split, List.append_assoc]⟩
  have bound := base.longest (ctx.infix route sub) branch
  simp only [List.length_append, List.length_cons] at bound
  omega

/-- If the omitted neighbour is a leaf then this tree is exactly the claw. -/
theorem BranchBase.claw {b p : ℕ} {tail : List ℕ} (base : BranchBase G K b p tail)
    (ctx : TreeContext G K) (leaf : TreeLeaf G K p) : K.card = 4 := by
  have edge := (List.isChain_cons_cons.1 base.route.chain).1
  have bp := edge.2.2.1.nb
  obtain ⟨x,hx,y,hy,star⟩ := base.branch.with_first bp
  have nil : tail = [] := by
    cases tail with
    | nil => rfl
    | cons z zs =>
      have pz := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 base.route.chain).2).1
      obtain ⟨_,_,_,only⟩ := leaf
      have eq := (only b edge.1 bp.symm).trans (only z pz.2.1 pz.2.2.1.nb).symm
      exact False.elim ((List.nodup_cons.1 base.route.distinct).1 (by simp [eq]))
  have close := ctx.tree.source.propagate edge.1 (fun z => z = b ∨ Nb G b z) (Or.inl rfl)
    (fun {i j} link inside => by
      rcases inside with rfl | bi
      · exact Or.inr link.2.2.nb
      by_cases bj : j = b
      · exact Or.inl bj
      have triple := (ctx.extend (ctx.edge link.1 edge.1 bi.symm) link.2.1 link.2.2.nb bj).reverse
      have forward : TreeRoute G K [b,i,j] := by simpa using triple
      have impossible := base.longest forward base.branch
      simp [nil] at impossible)
  have form : K = {b,p,x,y} := by
    ext w
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hw
      exact (close w hw).imp_right ((star.nb w).1)
    · rintro (rfl | rfl | rfl | rfl)
      · exact edge.1
      · exact edge.2.1
      · exact hx
      · exact hy
  rw [form]
  simp [ctx.oriented.ne_of_nb star.nb₁, ctx.oriented.ne_of_nb star.nb₂,
    ctx.oriented.ne_of_nb star.nb₃, star.ab, star.ac, star.bc]

end Seven
