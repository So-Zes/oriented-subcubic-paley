module

public import Mathlib

@[expose] public section

namespace Seven

/-- Count arcs with both endpoints in the given set. A list also allows intermediate
replacements to be counted before establishing that their arcs form a simple graph. -/
def insideCount {V : Type*} [DecidableEq V] (edges : List (V × V)) (s : Finset V) : ℕ :=
  edges.countP fun e => decide (e.1 ∈ s ∧ e.2 ∈ s)

/-- Three incidences per vertex, less the two used by each internal arc. -/
def cutDeficit {V : Type*} [DecidableEq V] (edges : List (V × V)) (s : Finset V) : ℤ :=
  3 * (s.card : ℤ) - 2 * (insideCount edges s : ℤ)

def sparseOn {V : Type*} [DecidableEq V] (edges : List (V × V)) (vertices : Finset V) : Prop :=
  ∀ s ⊆ vertices, s.Nonempty → 3 ≤ cutDeficit edges s

/-- Crossing obstructions can be bounded using their union and intersection. -/
theorem deficit_submodular {V : Type*} [DecidableEq V] (edges : List (V × V)) (s t : Finset V) :
    cutDeficit edges (s ∪ t) + cutDeficit edges (s ∩ t) ≤
      cutDeficit edges s + cutDeficit edges t := by
  have super (es : List (V × V)) :
      insideCount es s + insideCount es t ≤
        insideCount es (s ∪ t) + insideCount es (s ∩ t) := by
    induction es with
    | nil => simp [insideCount]
    | cons e es ih =>
      obtain ⟨a, b⟩ := e
      by_cases has : a ∈ s <;> by_cases hat : a ∈ t <;>
        by_cases hbs : b ∈ s <;> by_cases hbt : b ∈ t <;>
        simp [insideCount, *] at ih ⊢ <;> omega
  have hi := super edges
  have hc := Finset.card_union_add_card_inter s t
  unfold cutDeficit
  omega

end Seven
