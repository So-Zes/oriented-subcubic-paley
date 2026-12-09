module

public import Draft.Core.DoubleMinimal
public import Draft.Core.TreeClosure
public import Draft.Parts.Arcs.Sparse

@[expose] public section

/-!
# Colouring the inequality and tree replacements of a four-pole

The sparse criterion gives the single inequality outright and rules out
every proper arc subgraph of a double inequality as an obstruction. For a
tree replacement every proper vertex deletion has a map.
-/

namespace Seven

variable {G J : Finset (ℕ × ℕ)} {X : Finset ℕ} {n z w : ℕ}

theorem C4C.one_inequality (h : C4C G) (sub : X ⊆ supp G) (large : 2 ≤ X.card)
    {p q : ℕ} (hp : OuterAt G X p) (hq : OuterAt G X q) (ne : p ≠ q) :
    ∃ f, QMap (del G X) f ∧ f p ≠ f q := by
  obtain ⟨A, d, sparse, readMap⟩ := h.one_inequality_surgery sub large hp hq ne
  exact readMap (maps_of_sparse d sparse)

theorem exists_doublePatch (ends : Fin 4 ↪ ℕ) (outer : ∀ i, OuterAt G X (ends i)) :
    ∃ P : DoublePatch G X, P.ends = ends := by
  obtain ⟨fresh, dis⟩ := exists_fresh_embedding (supp G) 2
  exact ⟨⟨ends, outer, fresh 0, fresh 1, dis 0, dis 1, fresh.injective.ne (by decide +kernel)⟩, rfl⟩

theorem DoublePatch.maps_proper (P : DoublePatch G X) (h : C4C G) (sub : X ⊆ supp G)
    (large : 2 ≤ X.card) (room : X.card + 3 ≤ (supp G).card) (four : (cut G X).card = 4)
    {C : Finset (ℕ × ℕ)} (small : C ⊂ P.graph) : Maps C := by
  exact maps_of_sparse (Subcubic.mono small.subset (P.legal h).2)
    (P.proper_arc_sparse h sub large room four small)

theorem DoublePatch.maps_or_obstruction (P : DoublePatch G X) (h : CoreFailure n G)
    (s : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap)
    (sub : X ⊆ supp G) (large : 3 ≤ X.card) (room : X.card + 3 ≤ (supp G).card)
    (four : (cut G X).card = 4) :
    (∃ f, QMap (del G X) f ∧ f (P.ends 0) ≠ f (P.ends 1) ∧
      f (P.ends 2) ≠ f (P.ends 3)) ∨ Obstruction P.graph := by
  by_cases good : Maps P.graph
  · obtain ⟨f, hf⟩ := good
    exact Or.inl ⟨f, P.read_map hf⟩
  · obtain ⟨T, inc, bad⟩ := h.obstruction_smaller s (P.legal h.graph).1 (P.legal h.graph).2
      (P.smaller sub large) good
    by_cases eq : T = P.graph
    · exact Or.inr (eq ▸ bad)
    · exact False.elim (sound _ bad (P.maps_proper h.graph sub (by omega) room four
        (Finset.ssubset_iff_subset_ne.2 ⟨inc, eq⟩)))

/-- Every subgraph missing a vertex of a cubic three-edge-connected graph
maps, including subgraphs which are not induced. -/
theorem maps_of_missing_vertex {A H : Finset (ℕ × ℕ)}
    (cubic : ∀ v ∈ supp A, deg A v = 3)
    (three : ∀ Y ⊂ supp A, Y.Nonempty → 3 ≤ (cut A Y).card)
    (inc : H ⊆ A) (missing : supp H ≠ supp A) : Maps H := by
  obtain ⟨v, hv, free⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.2 ⟨supp_mono inc, missing⟩)
  have small : H ⊆ del A {v} := by
    intro e he
    refine mem_del.2 ⟨inc he, ?_, ?_⟩
    · exact fun eq => free (Finset.mem_singleton.1 eq ▸ fst_mem_supp he)
    · exact fun eq => free (Finset.mem_singleton.1 eq ▸ snd_mem_supp he)
  exact Maps.mono small (maps_del_of_three cubic three ⟨v, Finset.mem_singleton_self v, hv⟩)

theorem EdgeClosure.smaller (m : EdgeClosure G J (supp G \ X) z w) (sub : X ⊆ supp G)
    (large : 3 ≤ X.card) : (supp J).card < (supp G).card := by
  rw [m.support]
  have := Finset.card_insert_le z (insert w (supp G \ X))
  have := Finset.card_insert_le w (supp G \ X)
  have := Finset.card_sdiff_add_card_eq_card sub
  omega

/-- In a tree replacement without a map an obstruction supplied by Theorem S
spans every vertex of the completed cubic graph. -/
theorem EdgeClosure.maps_or_spanning (m : EdgeClosure G J (supp G \ X) z w)
    (h : CoreFailure n G) (s : Stmt.ObstructionTheorem) (sound : Stmt.ObstructionNoMap)
    (sub : X ⊆ supp G) (large : 3 ≤ X.card) (room : 3 ≤ (supp G \ X).card)
    (four : (cut G X).card = 4) :
    Maps J ∨ ∃ A ⊆ J, Obstruction A ∧ supp A = supp J := by
  by_cases good : Maps J
  · exact Or.inl good
  · obtain ⟨A, inc, bad⟩ := h.obstruction_smaller s m.oriented
      (subcubic_of_supp fun v hv => (m.cubic v hv).le) (m.smaller sub large) good
    refine Or.inr ⟨A, inc, bad, ?_⟩
    by_contra missing
    exact sound _ bad (maps_of_missing_vertex m.cubic (m.three h.graph sub (by omega) room four)
      inc missing)

end Seven
