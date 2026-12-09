module

public import Draft.Core.SpanningFrame

@[expose] public section

/-! # Simultaneous link checks for run arms and a shared arm -/

namespace Seven.MoveFamily.Choices

open Finset PathWord LegCut

variable {G : ArcPin.ArcSet} {K V A : Finset ℕ} {T : MoveCatalog G K V A} {ps : List ArcPin}
    (C : T.family.Choices ps)

theorem mixed_links {xs : List ℕ} {last : ℕ} (Z : ArmZone G K V A) (o : Oriented G) (g : ℕ → Colour)
    (runs : ∀ m ∈ C.openRuns, QMap (chainLinks m) g)
    (shared : ∀ a ∈ C.sharedVariables, ∃ x ∈ V, ∃ y ∈ V, ∃ q s,
      Star G a x y q ∧ SArc G s a q ∧ incident s (g a) (g q)) :
    QMap (C.word Z o xs last).links g := by
  apply C.open_links_map Z o g
  rintro ⟨i,j⟩ edge outI outJ live
  have verify (a : ℕ) (h : a ∈ C.openVariables) (touch : i=a ∨ j=a) : paley (g i) (g j) := by
    rcases mem_union.1 (C.open_partition ▸ h) with inD | inRun
    · obtain ⟨x,hx,y,hy,q,s,star,wire,ok⟩ := shared a inD
      rcases touch with rfl | rfl
      · rcases (star.nb j).1 (Nb.of_mem edge) with eq | eq | rfl
        · exact False.elim (outJ (eq.symm ▸ hx))
        · exact False.elim (outJ (eq.symm ▸ hy))
        · exact incident_true.1 ((wire.unique o (sarc_true.2 edge)) ▸ ok)
      · rcases (star.nb i).1 (Nb.of_mem' edge) with eq | eq | rfl
        · exact False.elim (outI (eq.symm ▸ hx))
        · exact False.elim (outI (eq.symm ▸ hy))
        · exact incident_false.1 ((wire.unique o (sarc_false.2 edge)) ▸ ok)
    · obtain ⟨m,hm,arm⟩ := mem_biUnion.1 inRun
      obtain ⟨on,paired,_⟩ := mem_filter.1 hm
      have joined : i ∈ m.arms ∨ j ∈ m.arms :=
        touch.elim (fun eq => Or.inl (eq.symm ▸ arm)) (fun eq => Or.inr (eq.symm ▸ arm))
      have site := T.open_run_links o on paired edge outI outJ joined
      obtain ⟨left,middle,right⟩ := (chain_maps m g).1 (runs _ hm)
      change (i,j)=(m.left,m.first) ∨ (i,j)=(m.first,m.last) ∨ (i,j)=(m.last,m.right) at site
      rcases site with h | h | h
      · simpa only [(Prod.mk.inj h).1,(Prod.mk.inj h).2] using left
      · simpa only [(Prod.mk.inj h).1,(Prod.mk.inj h).2] using middle
      · simpa only [(Prod.mk.inj h).1,(Prod.mk.inj h).2] using right
  exact live.elim (fun h => verify i h (Or.inl rfl)) (fun h => verify j h (Or.inr rfl))

end Seven.MoveFamily.Choices
