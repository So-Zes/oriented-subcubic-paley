module

public import Draft.Core.DirectRequests

@[expose] public section

/-!
# Requests in a graph of girth at least five

Lemma 6.1 permits any number of disjoint inequality requests, within the
strict order budget, and at most one directed arc. These hypotheses also
allow an inequality to repeat the very same ordered pair as the direct arc.
-/

namespace Seven

/-- All legal requests on the actual ports can be realized if the directly augmented exterior is obstruction-free. -/
theorem CoreFailure.requests_free {n G} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (inner : ObstructionTipSquare) (girth : Girth5 G)
    {X : Finset ℕ} (hX : X ⊆ supp G) (D R : Finset (ℕ × ℕ))
    (free : ∀ S ⊆ del G X ∪ D, ¬ Obstruction S) (size : R.card < X.card) (sep : SeparatePorts (D ∪ R))
    (ne : ∀ p ∈ D ∪ R, p.1 ≠ p.2)
    (outer : ∀ p ∈ D ∪ R, ∀ v ∈ portPair p, OuterAt G X v)
    (opp : ∀ p ∈ D, (p.2,p.1) ∉ G) :
    ∃ f, QMap (del G X ∪ D) f ∧ ∀ p ∈ R, f p.1 ≠ f p.2 := by
  let B := del G X ∪ D
  have direct : D ⊆ D ∪ R := Finset.subset_union_left
  have paths : R \ D ⊆ D ∪ R := Finset.sdiff_subset.trans Finset.subset_union_right
  obtain ⟨o, d, old⟩ := legal_direct_requests h.graph.oriented h.subcubic (sep.mono direct)
    (fun p hp => ne p (direct hp)) (fun p hp => outer p (direct hp)) opp
  have unaltered (p : ℕ × ℕ) (hp : p ∈ R \ D) (v : ℕ) (vp : v ∈ portPair p) :
      deg B v ≤ 2 ∧ ∀ w, Nb B v w → Nb G v w := by
    have unused := port_unused_direct sep hp vp
    have le := deg_union_le (del G X) D v
    rw [deg_eq_zero.2 unused, Nat.add_zero] at le
    refine ⟨le.trans ((outer p (paths hp) v vp).capacity h.graph.oriented h.subcubic), ?_⟩
    intro w hw
    rcases nb_union.1 hw with a | b
    · exact (nb_del.1 a).1
    · exact False.elim (unused b.left_mem)
  obtain ⟨f, map, inequalities⟩ := h.route_free s inner girth hX B (R \ D) free
    o d old ((Finset.card_le_card Finset.sdiff_subset).trans_lt size)
    (fun p hp v vp => (outer p (paths hp) v vp).mem_exterior)
    (fun p hp => ne p (paths hp)) (sep.mono paths)
    (fun p hp => ⟨(unaltered p hp p.1 (by simp [portPair])).1,
      (unaltered p hp p.2 (by simp [portPair])).1⟩) (fun p hp v hv => (unaltered p hp v hv).2)
  refine ⟨f, map, fun p hp => ?_⟩
  by_cases hd : p ∈ D
  · have arc := map p (Finset.mem_union_right _ hd)
    intro eq
    rw [eq] at arc
    exact paley_extension.1.1 _ _ arc arc
  · exact inequalities p (Finset.mem_sdiff.2 ⟨hp, hd⟩)

/-- Lemma 6.1 on the actual ports of a deleted patch. -/
theorem CoreFailure.requests {n G} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (inner : ObstructionTipSquare) (ends : ShortAfterErase) (girth : Girth5 G)
    {X : Finset ℕ} (hX : X ⊆ supp G) (D R : Finset (ℕ × ℕ))
    (one : D.card ≤ 1) (size : R.card < X.card) (sep : SeparatePorts (D ∪ R))
    (ne : ∀ p ∈ D ∪ R, p.1 ≠ p.2)
    (outer : ∀ p ∈ D ∪ R, ∀ v ∈ portPair p, OuterAt G X v)
    (opp : ∀ p ∈ D, (p.2,p.1) ∉ G) :
    ∃ f, QMap (del G X ∪ D) f ∧ ∀ p ∈ R, f p.1 ≠ f p.2 := by
  obtain ⟨e, cover⟩ := Finset.card_le_one_iff_subset_singleton.1 one
  apply h.requests_free s inner girth hX D R _ size sep ne outer opp
  intro S sub
  apply free_insert_of_girth ends (girth.del X) e S
  apply sub.trans (Finset.union_subset (Finset.subset_insert ..) ?_)
  intro p hp
  exact Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 (cover hp)))

end Seven
