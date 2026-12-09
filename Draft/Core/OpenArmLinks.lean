module

public import Draft.Core.MoveWords
public import Draft.Core.LegPorts

@[expose] public section

/-! # All surviving links of the physical open variables

An unconverted run contributes the three arcs of its directed chain.
A shared arm contributes its one exterior arc, with the opposite sense
to both incidences at the tree. Exterior vertices may coincide between runs.
-/

namespace Seven

open Finset PathWord

variable {G : ArcPin.ArcSet} {K V A : Finset ℕ}

theorem MoveCatalog.open_run_links (T : MoveCatalog G K V A) (o : Oriented G) {m : LegMove}
    (hm : m ∈ T.family.moves) (pair : m.first≠m.last) {e : ℕ × ℕ} (edge : e ∈ G)
    (out₁ : e.1 ∉ V) (out₂ : e.2 ∉ V) (touch : e.1 ∈ m.arms ∨ e.2 ∈ m.arms) :
    e=(m.left,m.first) ∨ e=(m.first,m.last) ∨ e=(m.last,m.right) := by
  have M := T.family.valid m hm
  obtain ⟨_,va,vb⟩ := T.names _ hm
  rcases M.shape with ⟨s,_⟩ | ⟨run,L,R⟩
  · exact False.elim (pair s)
  rcases e with ⟨x,y⟩
  change x ∉ V at out₁
  change y ∉ V at out₂
  change x ∈ m.arms ∨ y ∈ m.arms at touch
  simp only [LegMove.arms,mem_insert,mem_singleton] at touch
  rcases touch with (rfl | rfl) | (rfl | rfl)
  · rcases (L.nb y).1 (Nb.of_mem edge) with h | h | h
    · exact False.elim (out₂ (h.symm ▸ va))
    · exact Or.inr (Or.inl (Prod.ext rfl h))
    · exact False.elim (o _ _ M.incoming (h ▸ edge))
  · rcases (R.nb y).1 (Nb.of_mem edge) with h | h | h
    · exact False.elim (out₂ (h.symm ▸ vb))
    · exact False.elim (o _ _ run.middle (h ▸ edge))
    · exact Or.inr (Or.inr (Prod.ext rfl h))
  · rcases (L.nb x).1 (Nb.of_mem' edge) with h | h | h
    · exact False.elim (out₁ (h.symm ▸ va))
    · exact False.elim (o _ _ run.middle (h ▸ edge))
    · exact Or.inl (Prod.ext h rfl)
  · rcases (R.nb x).1 (Nb.of_mem' edge) with h | h | h
    · exact False.elim (out₁ (h.symm ▸ vb))
    · exact Or.inr (Or.inl (Prod.ext h rfl))
    · exact False.elim (o _ _ M.outgoing (h ▸ edge))

theorem shared_open_ports {a x y : ℕ} (Z : ArmZone G K V A) (ctx : TreeContext G K) (d : Subcubic G)
    (clean : NoGoodRun G K) (ha : a ∈ A) (hx : x ∈ V) (hy : y ∈ V) (different : x≠y)
    (ax : Nb G a x) (ay : Nb G a y) :
    ∃ q s, Star G a x y q ∧ SArc G s a x ∧ SArc G s a y ∧ SArc G (!s) a q ∧ q ∉ K ∧ q ∉ A := by
  obtain ⟨q,star⟩ := exists_star₂ ctx.oriented (ctx.cubic _ ax.left_mem) ax ay different
  have ext := Z.outside _ ha
  obtain ⟨s,sy,sq⟩ := (star.not_blocks_iff ctx.oriented).1 (ctx.tree.exterior_smooth ext (Z.sites hx))
  obtain ⟨t,tx,tq⟩ := (star.swap₁.not_blocks_iff ctx.oriented).1 (ctx.tree.exterior_smooth ext (Z.sites hy))
  have eq := Bool.not_inj (sq.unique ctx.oriented tq)
  have sx : SArc G s a x := eq ▸ tx
  have blocked := star.rot.rot.blocks_iff.2 ⟨s,sx,sy⟩
  exact ⟨q,s,star,sx,sy,sq,fun inK => (ctx.tree.exterior_smooth ext inK) blocked,
    fun seen => clean.double_isolated ctx.oriented d ctx.tree ext (Z.sites hx) (Z.sites hy) different
      ax ay (Z.outer seen) star.nb₃⟩

namespace MoveFamily.Choices

variable {T : MoveCatalog G K V A} {ps : List ArcPin} (C : T.family.Choices ps)

theorem unconverted_shore {m : LegMove} (hm : m ∈ T.family.moves) (open' : C.mode m=none) :
    m.old ∈ C.conditions :=
  mem_biUnion.2 ⟨m,hm,by simp [open',LegMove.shore]⟩

/-- It suffices to check the actual incidences touching each open variable.
The two path sites of a run or shared arm are automatically deleted. -/
theorem open_links_map {xs : List ℕ} {last : ℕ} (Z : ArmZone G K V A) (o : Oriented G)
    (f : ℕ → Fin 7) (verify : ∀ e ∈ G, e.1 ∉ V → e.2 ∉ V → e.1 ∈ C.openVariables ∨ e.2 ∈ C.openVariables →
      paley (f e.1) (f e.2)) : QMap (C.word Z o xs last).links f := by
  intro e he
  obtain ⟨survives,touch⟩ := mem_filter.1 he
  obtain ⟨inner,a,b⟩ := mem_del.1 survives
  exact verify e (del_subset inner) a b touch

theorem run_links_map {xs : List ℕ} {last : ℕ} (Z : ArmZone G K V A) (o : Oriented G) (f : ℕ → Fin 7)
    (cover : ∀ x ∈ C.openVariables, ∃ m ∈ T.family.moves, m.first≠m.last ∧ x ∈ m.arms ∧
      paley (f m.left) (f m.first) ∧ paley (f m.first) (f m.last) ∧ paley (f m.last) (f m.right)) :
    QMap (C.word Z o xs last).links f := by
  apply C.open_links_map Z o f
  intro e edge out₁ out₂ touch
  rcases touch with left | right
  · obtain ⟨m,hm,pair,arm,good⟩ := cover _ left
    rcases T.open_run_links o hm pair edge out₁ out₂ (Or.inl arm) with eq | eq | eq <;> rw [eq]
    exacts [good.1,good.2.1,good.2.2]
  · obtain ⟨m,hm,pair,arm,good⟩ := cover _ right
    rcases T.open_run_links o hm pair edge out₁ out₂ (Or.inr arm) with eq | eq | eq <;> rw [eq]
    exacts [good.1,good.2.1,good.2.2]

theorem shared_links_map {xs : List ℕ} {last : ℕ} (Z : ArmZone G K V A) (o : Oriented G)
    {a x y q : ℕ} (star : Star G a x y q) (hx : x ∈ V) (hy : y ∈ V) {s : Bool} (wire : SArc G s a q)
    (only : C.openVariables={a}) (f : ℕ → Fin 7) (allowed : incident s (f a) (f q)) :
    QMap (C.word Z o xs last).links f := by
  apply C.open_links_map Z o f
  rintro ⟨i,j⟩ edge hi hj touch
  change i ∈ C.openVariables ∨ j ∈ C.openVariables at touch
  rw [only] at touch
  rcases touch with hit | hit
  · obtain rfl := mem_singleton.1 hit
    rcases (star.nb j).1 (Nb.of_mem edge) with eq | eq | eq
    · exact False.elim (hj (eq.symm ▸ hx))
    · exact False.elim (hj (eq.symm ▸ hy))
    · subst j
      have sense := wire.unique o (sarc_true.2 edge)
      exact incident_true.1 (sense ▸ allowed)
  · obtain rfl := mem_singleton.1 hit
    rcases (star.nb i).1 (Nb.of_mem' edge) with eq | eq | eq
    · exact False.elim (hi (eq.symm ▸ hx))
    · exact False.elim (hi (eq.symm ▸ hy))
    · subst i
      have sense := wire.unique o (sarc_false.2 edge)
      exact incident_false.1 (sense ▸ allowed)

end MoveFamily.Choices
end Seven
