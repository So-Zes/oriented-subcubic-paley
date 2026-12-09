module

public import Draft.Core.Induction

@[expose] public section

/-!
# One requested arc

An obstruction in a girth-five graph augmented by one arc would retain a short
cycle after that arc was erased. In particular neither a clean-cycle ordering
nor the path argument of §10.1 needs to attach auxiliary inequality paths.
-/

namespace Seven

/-- The short-cycle fact about ends of obstructions, expressed on natural
vertex names as used by surgeries. -/
def ShortAfterErase : Prop :=
  ∀ S : Finset (ℕ × ℕ), Obstruction S → ∀ e, ¬ Girth5 (S.erase e)

theorem free_insert_of_girth (ends : ShortAfterErase) {B : Finset (ℕ × ℕ)}
    (girth : Girth5 B) (e : ℕ × ℕ) :
    ∀ S ⊆ insert e B, ¬ Obstruction S := by
  intro S sub obstruction
  exact ends S obstruction e (girth.mono (Finset.subset_insert_iff.1 sub))

/-- The new endpoints may be isolated in the remainder. Both belonged to the
original exterior, so the order still drops strictly. -/
theorem supp_insert_exterior {G : Finset (ℕ × ℕ)} {X : Finset ℕ} {p q : ℕ}
    (hp : p ∈ supp G \ X) (hq : q ∈ supp G \ X) :
    supp (insert (p, q) (del G X)) ⊆ supp G \ X := by
  rw [supp_insert]
  exact Finset.union_subset (Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq)) supp_del

/-- Strict order bound for any surgery with all its vertices in the exterior
and fewer new vertices than were deleted. -/
theorem smaller_of_exterior {G J : Finset (ℕ × ℕ)} {X Z : Finset ℕ}
    (hX : X ⊆ supp G) (support : supp J ⊆ (supp G \ X) ∪ Z) (small : Z.card < X.card) :
    (supp J).card < (supp G).card := by
  have h := Finset.card_le_card support
  have k := Finset.card_union_le (supp G \ X) Z
  have l := Finset.card_sdiff_add_card_eq_card hX
  omega

/-- The one-arc surgery has all three hypotheses needed by Theorem S. -/
theorem legal_arc_request {G : Finset (ℕ × ℕ)} {X : Finset ℕ} {p q : ℕ}
    (o : Oriented G) (d : Subcubic G) (hX : X ⊆ supp G) (hn : X.Nonempty)
    (hp : OuterAt G X p) (hq : OuterAt G X q) (ne : p ≠ q) (opp : (q, p) ∉ G) :
    Oriented (insert (p, q) (del G X)) ∧ Subcubic (insert (p, q) (del G X)) ∧
      (supp (insert (p, q) (del G X))).card < (supp G).card := by
  refine ⟨oriented_insert.2 ⟨ne, fun h => opp (del_subset h), o.del X⟩,
    subcubic_insert_ports (d.del X) ne (hp.capacity o d) (hq.capacity o d), ?_⟩
  apply smaller_of_exterior (Z := ∅) hX
  · simpa using supp_insert_exterior hp.mem_exterior hq.mem_exterior
  · simpa using Finset.card_pos.2 hn

/-- A single directed request, including when the requested arc is present in
the original graph. No separation hypothesis beyond distinct ports is used. -/
theorem CoreFailure.one_arc {n G} (h : CoreFailure n G) (s : Stmt.ObstructionTheorem)
    (ends : ShortAfterErase) (girth : Girth5 G)
    {X : Finset ℕ} (hn : X.Nonempty) (hX : X ⊆ supp G)
    {p q : ℕ} (hp : OuterAt G X p) (hq : OuterAt G X q) (ne : p ≠ q) (opp : (q, p) ∉ G) :
    ∃ f, QMap (del G X) f ∧ paley (f p) (f q) := by
  obtain ⟨o, d, small⟩ := legal_arc_request h.graph.oriented h.subcubic hX hn hp hq ne opp
  obtain ⟨f, hf⟩ := h.map_smaller s o d small (free_insert_of_girth ends (girth.del X) _)
  exact ⟨f, fun e he => hf e (Finset.mem_insert_of_mem he), hf (p,q) (Finset.mem_insert_self ..)⟩

end Seven
