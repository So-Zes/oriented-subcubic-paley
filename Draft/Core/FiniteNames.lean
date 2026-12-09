module

public import Draft.Core.FiniteFourPole
public import Draft.Core.SmallTemplate
public import Draft.Core.BetaChart

@[expose] public section

/-!
# Transporting a cubic completion to its ten-site template

The extra arc of a cubic completion has both ends in the support of
the obstruction. Tree-centre deletion and disjoint arc deletion commute
with the resulting renaming on its support.
-/

namespace Seven.Bounded
open SquareChain

theorem complete_names {J : Finset (ℕ × ℕ)} (finite : BoundedTreeCompletion J)
    (ori : Oriented J) (cubic : ∀ v ∈ supp J, deg J v=3) : ∃ M, Complete M ∧ Copy M J := by
  obtain ⟨S,model,added⟩ := finite
  obtain ⟨A,shape,g,inj,eq⟩ := template model
  have finish {M : Finset ModelEdge} (named : J=ren g M) (inject : Set.InjOn g (supp M))
      (form : M=A ∨ ∃ e ∉ A, e.1 ∈ supp A ∧ e.2 ∈ supp A ∧ M=insert e A) : Complete M ∧ Copy M J := by
    have on : Oriented (ren g M) := named ▸ ori
    refine ⟨⟨⟨A,shape,form⟩,fun u v uv vu => on _ _ (map_mem_ren uv) (map_mem_ren vu),?_⟩,g,inject,named⟩
    intro v hv
    have full : g v ∈ supp J := by rw [named,supp_ren]; exact Finset.mem_image_of_mem _ hv
    have d := cubic (g v) full
    rwa [named,deg_ren inject hv] at d
  rcases added with rfl | ⟨e,missing,joined⟩
  · exact ⟨A,finish eq inj (Or.inl rfl)⟩
  · have included : e ∈ J := joined ▸ Finset.mem_insert_self ..
    have all (v) (hv : v ∈ supp J) : v ∈ supp S := by
      by_contra old
      have d := cubic v hv
      rw [joined,deg_insert missing,deg_eq_zero.2 old] at d
      split_ifs at d <;> omega
    have before (v) (hv : v ∈ supp J) : ∃ x ∈ supp A, g x=v := by
      have old := all v hv
      rwa [eq,supp_ren,Finset.mem_image] at old
    obtain ⟨p,hp,pa⟩ := before e.1 (fst_mem_supp included)
    obtain ⟨q,hq,qa⟩ := before e.2 (snd_mem_supp included)
    have mapped : (g p,g q)=e := Prod.ext pa qa
    have absent : (p,q) ∉ A := fun h => missing (eq ▸ mapped ▸ map_mem_ren h)
    have support : supp (insert (p,q) A) = supp A := by simp [supp_insert,hp,hq]
    have result : J=ren g (insert (p,q) A) := by rw [ren_insert,mapped,← eq,joined]
    exact ⟨_,finish result (support ▸ inj) (Or.inr ⟨_,absent,hp,hq,rfl⟩)⟩

theorem ren_del_pair {U T : Type*} [DecidableEq U] [DecidableEq T] {A : Finset (U × U)} {g : U → T}
    (inj : Set.InjOn g (supp A)) {p q : U} (hp : p ∈ supp A) (hq : q ∈ supp A) :
    ren g (del A {p,q}) = del (ren g A) {g p,g q} := by
  have away {v} (hv : v ∈ supp A) : g v ∉ ({g p,g q} : Finset T) ↔ v ∉ ({p,q} : Finset U) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun e => ⟨fun eq => e.1 (congrArg g eq),fun eq => e.2 (congrArg g eq)⟩,
      fun e => ⟨fun eq => e.1 (inj hv hp eq),fun eq => e.2 (inj hv hq eq)⟩⟩
  ext d
  constructor
  · rintro given
    obtain ⟨e,edge,rfl⟩ := mem_ren.1 given
    obtain ⟨he,a,b⟩ := mem_del.1 edge
    exact mem_del.2 ⟨map_mem_ren he,(away (fst_mem_supp he)).2 a,(away (snd_mem_supp he)).2 b⟩
  · intro given
    obtain ⟨mem,a,b⟩ := mem_del.1 given
    obtain ⟨e,he,rfl⟩ := mem_ren.1 mem
    exact map_mem_ren (mem_del.2 ⟨he,(away (fst_mem_supp he)).1 a,(away (snd_mem_supp he)).1 b⟩)

theorem preimage_carved {G B : Finset (ℕ × ℕ)} {M : Finset ModelEdge} {g : Fin 10 → ℕ}
    (inj : Set.InjOn g (supp M)) (named : G=ren g M) (cut : Carved G B) :
    ∃ A ⊆ M, B=ren g A ∧ Carved M A := by
  subst G
  cases cut with
  | @tree u v edge common eq =>
    obtain ⟨⟨p,q⟩,he,same⟩ := mem_ren.1 edge
    obtain ⟨pa,qa⟩ := Prod.mk.inj same
    subst u
    subst v
    refine ⟨_,del_subset,eq.trans (ren_del_pair inj (fst_mem_supp he) (snd_mem_supp he)).symm,
      .tree he (fun z pz qz => common (g z) (pz.ren (g:=g)) (qz.ren (g:=g))) rfl⟩
  | @arcs e f left right apart six eq =>
    obtain ⟨p,hp,rfl⟩ := mem_ren.1 left
    obtain ⟨q,hq,rfl⟩ := mem_ren.1 right
    have dis : PairTable.Apart p q := ⟨fun k => apart.1 (congrArg g k),fun k => apart.2.1 (congrArg g k),
      fun k => apart.2.2.1 (congrArg g k),fun k => apart.2.2.2 (congrArg g k)⟩
    have qp : q ≠ p := fun eq => dis.1 (congrArg Prod.fst eq.symm)
    have hq' := Finset.mem_erase.2 ⟨qp,hq⟩
    have sub := Finset.erase_subset p M
    have inj' : Set.InjOn g (supp (M.erase p)) := inj.mono (by exact_mod_cast supp_mono sub)
    have upper : 6 ≤ (supp M).card := by rwa [card_supp_ren inj] at six
    refine ⟨_,(Finset.erase_subset ..).trans sub,?_,.arcs hp hq dis upper rfl⟩
    rwa [BetaChart.ren_erase inj' hq',BetaChart.ren_erase inj hp]

theorem finite_names {B : Finset (ℕ × ℕ)} (finite : FiniteFourPole B) :
    ∃ M A, Complete M ∧ Carved M A ∧ Copy A B := by
  obtain ⟨J,bound,ori,cubic,cut⟩ := finite
  obtain ⟨M,full,g,inj,named⟩ := complete_names bound ori cubic
  obtain ⟨A,sub,eq,carved⟩ := preimage_carved inj named cut
  exact ⟨M,A,full,carved,g,inj.mono (by exact_mod_cast supp_mono sub),eq⟩

end Seven.Bounded
