module

public import Draft.Core.TwoTreeRestore
public import Draft.Core.TwoSiteObstructions

@[expose] public section

/-!
# Exclusion of the two-site closed tree

Smoothing all four exterior arms and applying Theorem S leaves a graph
with a Paley map. The two adjacent sites and all four arms can then be
restored. In particular this covers the exceptional pair of mixed leaves
in §10 without a restriction on the direction between them.
-/

namespace Seven

private theorem two_tree_claw {G : Finset (ℕ × ℕ)} {K : Finset ℕ} (graph : C4C G)
    (tree : ClosedBlockingTree G K) (two : K.card = 2) : Nonempty (TwoTreeClaw G) := by
  obtain ⟨u,v,ne,rfl⟩ := Finset.card_eq_two.1 two
  have um : u ∈ ({u,v} : Finset ℕ) := by simp
  obtain ⟨w,hw,uw⟩ := tree.source.outgoing (by omega) um
  have wv : w = v := (Finset.mem_insert.1 hw).elim
    (fun eq => False.elim (graph.oriented.ne_of_nb uw.nb eq.symm)) Finset.mem_singleton.1
  have uv : Nb G u v := wv ▸ uw.nb
  let site (i : Bool) := if i then v else u
  have mid (i : Bool) : Nb G (site i) (site (!i)) := by cases i <;> first | exact uv | exact uv.symm
  choose a b st using fun i => exists_star₁ graph.oriented (graph.cubic _ (mid i).left_mem) (mid i)
  let arm (ij : Bool × Bool) := if ij.2 then b ij.1 else a ij.1
  have star (i : Bool) : Star G (site i) (site (!i)) (arm (i,false)) (arm (i,true)) := st i
  have cover (i : Bool) : ({site i,site (!i)} : Finset ℕ) = {u,v} := by
    cases i
    · rfl
    · exact Finset.pair_comm v u
  refine ⟨site,arm,star,fun i j => ?_⟩
  apply tree.exterior_smooth
  · rw [← cover i]
    have inc : Nb G (site i) (arm (i,j)) := by cases j; exact (star i).nb₂; exact (star i).nb₃
    have off : site (!i) ≠ arm (i,j) := by cases j; exact (star i).ab; exact (star i).ac
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using And.intro
      (graph.oriented.ne_of_nb inc).symm off.symm
  · rw [← cover i]
    exact Finset.mem_insert_self ..

theorem CoreFailure.no_two_tree {G : Finset (ℕ × ℕ)} {n : ℕ} {K : Finset ℕ}
    (failure : CoreFailure n G) (theoremS : Stmt.ObstructionTheorem) (girth : Girth5 G)
    (sep : NoSharedPentagon G) (two : K.card = 2) : ¬ ClosedBlockingTree G K := by
  intro tree
  obtain ⟨p⟩ := two_tree_claw failure.graph tree two
  obtain ⟨surgery⟩ := p.surgery failure.graph girth
  let A := surgery.family
  have orient := failure.graph.oriented
  have attached : TwoSites.Attached A.graph G A.marks A.middle p.site := by
    refine ⟨p.site_inj orient,fun b m => (Finset.mem_sdiff.1 (A.supp_bound m)).2 (p.site_mem b),
      ?_,p.edge false,?_⟩
    · intro e he b
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.1 he
      rw [A.middle_edge orient girth ht]
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.1 (surgery.all_arms ▸ ht)
      exact (p.site_arm orient i b j).symm
    · intro e he
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.1 he
      rw [A.middle_edge orient girth ht]
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.1 (surgery.all_arms ▸ ht)
      exact ⟨i,(p.contact i j).symm⟩
  have few : A.marks.card ≤ 4 := by
    calc
      _ ≤ A.arms.card := Finset.card_image_le
      _ = p.arms.card := congrArg Finset.card surgery.all_arms
      _ ≤ (Finset.univ : Finset (Bool × Bool)).card := Finset.card_image_le
      _ = 4 := by decide +kernel
  have ⟨o,sub,smaller⟩ := A.legal orient failure.subcubic girth p.subset_support ⟨_,p.site_mem false⟩
  exact failure.bad (surgery.restore orient girth (failure.map_smaller theoremS o sub smaller
    (TwoSites.obstruction_free (A.subdivision orient girth) attached girth sep few)))

end Seven
