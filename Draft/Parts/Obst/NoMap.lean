module

public import Draft.Parts.Obst.Search
public import Draft.Parts.Contract

@[expose] public section

/-!
# No member of the list has a map

`obstructionNoMap : Stmt.ObstructionNoMap`, for arc sets on any type (`obstruction_no_map`).
Chains: `chain_no_map` of `Parts.Basic`.  The four sporadic lists and their reversals: the search of
`Parts.Obst.Search` finds no labelling.
-/
namespace Seven.Obst
open Seven

theorem sporadic_nomap : ∀ l ∈ sporadic, srch paleyT (comp l) [] = false ∧
    srch paleyT (comp (l.map Prod.swap)) [] = false := by
  decide +kernel

theorem sporadic_noloop : ∀ l ∈ sporadic, (∀ e ∈ l, e.1 ≠ e.2) ∧ ∀ e ∈ l.map Prod.swap, e.1 ≠ e.2 := by
  decide +kernel

/-- a map of a copy of a list graph is a labelling of the list graph -/
theorem lmaps_of_arcsOf {V : Type*} [DecidableEq V] {k : ℕ} (g : Fin k → V) (l : List (Fin k × Fin k))
    (h : Maps (arcsOf g l)) : LMaps l := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f ∘ g, fun e he => hf _ (List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, rfl⟩))⟩

theorem obstruction_no_map {V : Type*} [DecidableEq V] {A : Finset (V × V)} (h : Obstruction A) : ¬ Maps A := by
  cases h with
  | chain h k _ => exact chain_no_map h k
  | sporadic l hl g _ =>
    intro m
    have := (lmaps_iff_srch l (sporadic_noloop l hl).1).1 (lmaps_of_arcsOf g l m)
    rw [(sporadic_nomap l hl).1] at this
    exact Bool.false_ne_true this
  | sporadicRev l hl g _ =>
    intro m
    have := (lmaps_iff_srch _ (sporadic_noloop l hl).2).1 (lmaps_of_arcsOf g _ m)
    rw [(sporadic_nomap l hl).2] at this
    exact Bool.false_ne_true this

theorem _root_.Seven.obstructionNoMap : Stmt.ObstructionNoMap := fun _ h => obstruction_no_map h

end Seven.Obst
