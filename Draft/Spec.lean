module

public import Mathlib

@[expose] public section

/-!
# Statement under formalization

`TargetProp` is the statement extracted from the draft manuscript.
This file is maintained by the human editor only.
-/

/-- An arc relation without loops and without pairs of opposite arcs. -/
def IsAsymmetric {n : ℕ} (D : Fin n → Fin n → Prop) : Prop :=
  ∀ u v, D u v → ¬ D v u

/-- The simple graph obtained by forgetting the directions of the arcs. -/
def underlying {n : ℕ} (D : Fin n → Fin n → Prop) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel D

open Classical in
/-- The number of vertices joined to `v` by an arc in one of the two directions. -/
noncomputable def valency {n : ℕ} (D : Fin n → Fin n → Prop) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun w => D v w ∨ D w v).card

/-- The two ends of every arc have different labels, and all arcs between two given label classes
have the same direction: if an arc goes from label `i` to label `j`, then no arc goes from label `j`
to label `i`. -/
def IsDirectedLabelling {n k : ℕ} (D : Fin n → Fin n → Prop) (c : Fin n → Fin k) : Prop :=
  (∀ u v, D u v → c u ≠ c v) ∧
    ∀ u v x y, D u v → D x y → c u = c y → c v ≠ c x

/-- Every connected digraph without loops and opposite arcs in which every vertex meets at most
three arcs has a directed labelling with seven labels. -/
def TargetProp : Prop :=
  ∀ (n : ℕ) (D : Fin n → Fin n → Prop), IsAsymmetric D → (underlying D).Connected →
    (∀ v, valency D v ≤ 3) → ∃ c : Fin n → Fin 7, IsDirectedLabelling D c
