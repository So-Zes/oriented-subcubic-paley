module

public import Draft.Core.FiniteNames
public import Draft.Core.BoundedCatalogue
public import Draft.Core.BoundedModelChecks
public import Draft.Core.ExteriorTable
public import Draft.Core.ExteriorPalette

@[expose] public section

/-!
# A colour menu on every bounded four-pole

The finite test locates an explicit row or an exterior subgraph denser
than cyclic four-connectivity permits. In the first case the renaming
transfers every assignment in the row to its actual four ports.
-/

namespace Seven.Bounded

private theorem carved_code {M A : Finset E} (closed : Complete M) (cut : Carved M A) :
    ∃ b, A=graph b ∧ passes b=true := by
  obtain ⟨m,mem,rfl⟩ := closed.listed
  cases cut with
  | @tree z w edge none eq =>
    refine ⟨cutPair m z w,eq.trans (graph_pair m z w).symm,?_⟩
    exact from_tree (m:=m) (e:=(z,w)) (checkedModels mem) edge none
  | @arcs e f he hf apart six eq =>
    have different : f≠e := fun same => apart.1 (congrArg Prod.fst same.symm)
    have second : f ∈ graph (omitArc m e) := by rw [graph_omit he]; exact Finset.mem_erase.2 ⟨different,hf⟩
    refine ⟨omitArc (omitArc m e) f,?_,from_arcs (m:=m) (e:=e) (f:=f) (checkedModels mem) he hf apart six⟩
    rw [graph_omit second,graph_omit he]
    exact eq

theorem finite_menu {G X t} (frame : FourFrame G X t) (h : C4C G) (finite : FiniteFourPole (del G X)) :
    HasMenu (del G X) t := by
  obtain ⟨M,A,whole,carved,g,inj,eq⟩ := finite_names finite
  obtain ⟨b,rfl,passed⟩ := carved_code whole carved
  rcases pass_read passed with good | ⟨d,mem,sub⟩
  · obtain ⟨r,ok,rfl⟩ := from_record good
    exact r.transfer frame h ok inj eq
  · have adj : ren g (graph d) ⊆ del G X := eq ▸ ren_mono sub
    have sparse := h.exterior_density frame.subset (by have := frame.large; omega)
      ((supp_mono adj).trans supp_del) (Y:=supp (ren g (graph d))) (A:=ren g (graph d))
    have localInj : Set.InjOn g (supp (graph d)) := inj.mono (by exact_mod_cast supp_mono sub)
    have sites := card_supp_ren localInj
    have edges := card_ren localInj
    have dense := dense_of_mem mem
    have bad := sparse (sites ▸ dense.1) (adj.trans del_subset) Finset.Subset.rfl
    rw [sites,edges] at bad
    have high := dense.2
    omega

end Seven.Bounded
