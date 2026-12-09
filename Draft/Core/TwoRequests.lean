module

public import Draft.Core.EndRobust
public import Draft.Core.SmallModels
public import Draft.Core.ExceptionalCut
public import Draft.Core.Requests

@[expose] public section

/-!
# Two disjoint arc requests

The middle vertices of inequality paths cannot occur in an obstruction.
Both directed requests then belong to the obstruction, since any single
deletion leaves a short cycle. The two ends and the finite model table
give the three possible refusals in the oriented exterior.
-/

namespace Seven
open PairTable ChainEnds

/-- The exceptional component in §6.2(iv), including the precise old cut
after the component is reunited with the patch. -/
def ExceptionalRequest (G : Finset (ℕ × ℕ)) (X : Finset ℕ) (e f : ℕ × ℕ) : Prop :=
  ∃ S ⊆ insert e (insert f (del G X)), Exceptional S ∧ e ∈ S ∧ f ∈ S ∧
    (supp S).card = 8 ∧ (cut G (X ∪ supp S)).card + 4 = (cut G X).card

private theorem both_needed {S B : Finset (ℕ × ℕ)} {e f : ℕ × ℕ} (bad : Obstruction S)
    (girth : Girth5 B) (sub : S ⊆ insert e (insert f B)) : e ∈ S ∧ e ∉ B := by
  have impossible (i : S ⊆ insert f B) : False :=
    (girth.mono (Finset.subset_insert_iff.1 i)).not_short ((obstruction_robust_nat bad).erase_self f)
  constructor
  · by_contra missing
    exact impossible fun a ha => (Finset.mem_insert.1 (sub ha)).resolve_left fun k => missing (k ▸ ha)
  · intro inside
    exact impossible (sub.trans (Finset.insert_subset (Finset.mem_insert_of_mem inside) Finset.Subset.rfl))

/-- Classification after the inequality paths have been removed. -/
theorem two_obstruction {G S : Finset (ℕ × ℕ)} {X : Finset ℕ} {e f : ℕ × ℕ}
    (c : C4C G) (girth : Girth5 G) (h : Obstruction S) (apart : Apart e f)
    (sub : S ⊆ insert e (insert f (del G X)))
    (sc : Subcubic (insert e (insert f (del G X)))) (out : supp S ⊆ supp G \ X) :
    Refuses G e f ∨ ExceptionalRequest G X e f := by
  have ⟨he, newE⟩ := both_needed h (girth.del X) sub
  have ⟨hf, newF⟩ := both_needed h (girth.del X) (e := f) (f := e) (by rwa [Finset.insert_comm])
  have old_sub : (S.erase e).erase f ⊆ del G X := Finset.subset_insert_iff.1 (Finset.subset_insert_iff.1 sub)
  rcases obstruction_models h with long | ⟨l, shape, model⟩
  · exact False.elim (((girth.del X).mono old_sub).not_short (long.short_after_two e f))
  rcases shape.pair_check with check | other
  · obtain ⟨g, inj, rfl⟩ := model
    exact Or.inl ((copy_refuses check inj (girth.del X) sub he hf apart).mono del_subset)
  · have ex : Exceptional S := other.elim (fun eq => Or.inl (eq ▸ model)) (fun eq => Or.inr (eq ▸ model))
    have ef : e ≠ f := fun eq => apart.1 (congrArg Prod.fst eq)
    exact Or.inr ⟨S,sub,ex,he,hf,ex.cubic.1,cubic_two_cut c ex.cubic.2 sub sc out ef he hf newE newF⟩

/-- Lemma 6.2 for two disjoint directed requests with arbitrary disjoint
inequality requests. The exceptional component is retained as an explicit
copy on the original natural vertex names. -/
theorem CoreFailure.two_requests {n G} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (inner : ObstructionTipSquare) (girth : Girth5 G) {X : Finset ℕ} (hX : X ⊆ supp G)
    (e f : ℕ × ℕ) (apart : Apart e f) (R : Finset (ℕ × ℕ))
    (size : R.card < X.card) (sep : SeparatePorts ({e,f} ∪ R))
    (ne : ∀ p ∈ ({e,f} ∪ R : Finset _), p.1 ≠ p.2)
    (outer : ∀ p ∈ ({e,f} ∪ R : Finset _), ∀ v ∈ portPair p, OuterAt G X v) :
    (∃ g, QMap (del G X ∪ {e,f}) g ∧ ∀ p ∈ R, g p.1 ≠ g p.2) ∨
      (e.2,e.1) ∈ G ∨ (f.2,f.1) ∈ G ∨ Refuses G e f ∨ ExceptionalRequest G X e f := by
  by_cases opp : (e.2,e.1) ∈ G ∨ (f.2,f.1) ∈ G
  · exact opp.elim (fun k => Or.inr (Or.inl k)) (fun k => Or.inr (Or.inr (Or.inl k)))
  have ok (p : ℕ × ℕ) (hp : p ∈ ({e,f} : Finset _)) : (p.2,p.1) ∉ G := by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact fun q => opp (Or.inl q)
    · obtain rfl := Finset.mem_singleton.1 hp
      exact fun q => opp (Or.inr q)
  by_cases obs : ∃ S ⊆ del G X ∪ {e,f}, Obstruction S
  · obtain ⟨S,sub,bad⟩ := obs
    have eq : del G X ∪ {e,f} = insert e (insert f (del G X)) := by
      ext a
      simp
    have incl : ({e,f} : Finset _) ⊆ {e,f} ∪ R := Finset.subset_union_left
    obtain ⟨_, sc, old⟩ := legal_direct_requests h.graph.oriented h.subcubic (sep.mono incl)
      (fun p hp => ne p (incl hp)) (fun p hp => outer p (incl hp)) ok
    exact Or.inr (Or.inr (Or.inr (two_obstruction h.graph girth bad apart (eq ▸ sub) (eq ▸ sc)
      ((supp_mono sub).trans old))))
  · exact Or.inl (h.requests_free s inner girth hX {e,f} R (fun S sub bad => obs ⟨S,sub,bad⟩)
      size sep ne outer ok)

end Seven
