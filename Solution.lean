module

public import Draft.Milestones

/-!
# Proofs of the statements in `Challenge.lean`

The definitions used by the statements are those of the proof development (`Draft/Spec.lean`,
`Draft/Lemmas/L02_Paley.lean`, `Draft/Parts/Basic.lean`); `Challenge.lean` repeats them unchanged.
Each theorem below follows in one step from one of the final theorems of `Draft/Milestones.lean`,
whose statements are fixed in `Draft/Parts/Contract.lean`:

* `main_theorem : Seven.Stmt.MainTheorem` (Theorem 2),
* `core_all : Seven.Stmt.CoreAll` (Theorem 1, as `∀ n, Seven.Core n`),
* `milestone_a : Seven.Stmt.MilestoneA` (Corollary 5),
* `milestone_b : Seven.Stmt.MilestoneB` (Corollary 4).
-/

@[expose] public section

namespace OrientedSubcubic
open Seven

theorem hom_to_paley_iff {n : ℕ} (D : Fin n → Fin n → Prop) (hD : IsAsymmetric D)
    (h3 : ∀ v, valency D v ≤ 3) :
    (∃ f : Fin n → Fin 7, ∀ u v, D u v → paley (f u) (f v)) ↔
      ¬ ∃ S : Finset (Fin n × Fin n), Obstruction S ∧ ∀ e ∈ S, D e.1 e.2 :=
  _root_.main_theorem D hD h3

theorem cubic_c4c_maps_to_paley (A : Finset (ℕ × ℕ)) (hA : C4C A) (h8 : 8 < (supp A).card) :
    Maps A :=
  _root_.core_all ((supp A).card + 1) A hA h8 (Nat.lt_succ_self _)

theorem seven_colouring_three_edge_connected_cubic {n : ℕ} (D : Fin n → Fin n → Prop)
    (hD : IsAsymmetric D) (h3 : ∀ v, valency D v = 3) (hc : (underlying D).IsEdgeConnected 3) :
    ∃ c : Fin n → Fin 7, IsDirectedLabelling D c :=
  _root_.milestone_a D hD h3 hc

theorem seven_colouring_no_triangle_no_K23 {n : ℕ} (D : Fin n → Fin n → Prop)
    (hD : IsAsymmetric D) (hconn : (underlying D).Connected) (h3 : ∀ v, valency D v ≤ 3)
    (htri : (underlying D).CliqueFree 3) (hK : ¬ HasK23 (underlying D)) :
    ∃ c : Fin n → Fin 7, IsDirectedLabelling D c :=
  _root_.milestone_b D hD hconn h3 htri hK

end OrientedSubcubic
