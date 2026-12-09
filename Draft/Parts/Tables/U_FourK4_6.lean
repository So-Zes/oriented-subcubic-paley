module

public import Draft.Parts.Kernel.Slice

@[expose] public section

/-!
# Four K4: the vertex 6 of the chain of three K4 replaced by a triangle

Every orientation of the graph with 10 vertices and the 15 edges below has a map to the tournament.
Bit slicing over all 2^15 orientations at once (estimated cost 45586).
-/
namespace Seven.Tables.U_FourK4_6
open Seven.Slice

/-- the edges -/
def E : List (Nat × Nat) := [(0, 1), (0, 2), (1, 2), (5, 6), (0, 3), (1, 4), (3, 4), (4, 6), (2, 5), (7, 8), (7, 9), (8, 9), (5, 7), (6, 8), (3, 9)]

/-- the check, over an abstract algebra -/
def prog {α : Type} (A : Alg α) : α :=
  (A.ex fun v4 => (A.when (mem 66 v4) (A.and (edge A 0 v4 6) (A.ex fun v5 => (A.and (A.ex fun v0 => (A.and (edge A v0 0 4) (A.ex fun v1 => (A.and (edge A v0 v1 0) (A.and (edge A v1 v4 5) (A.ex fun v2 => (A.and (edge A v0 v2 1) (A.and (edge A v1 v2 2) (edge A v2 v5 8))))))))) (A.ex fun v8 => (A.and (A.ex fun v6 => (A.and (edge A v5 v6 3) (A.and (edge A v4 v6 7) (edge A v6 v8 13)))) (A.ex fun v7 => (A.and (edge A v7 v8 9) (A.and (edge A v5 v7 12) (A.ex fun v9 => (A.and (edge A v7 v9 10) (A.and (edge A v8 v9 11) (edge A 0 v9 14))))))))))))))

set_option maxRecDepth 100000 in
theorem ok : Nat.beq (prog (num (List.replicate 15 2))) (ones (List.replicate 15 2)) = true := by decide +kernel

theorem universal : Universal E := by
  intro o
  have h := use ok (ok_two o 15) (P := prog (sem fun j => (o j).toNat)) (by unfold prog; slice_rel (ok_two o 15))
  obtain ⟨v4, h4, _, e6, ⟨v5, h5, ⟨v0, h0, e4, ⟨v1, h1, e0, e5, ⟨v2, h2, e1, e2, e8⟩⟩⟩, ⟨v8, h8, ⟨v6, h6, e3, e7, e13⟩, ⟨v7, h7, e9, e12, ⟨v9, h9, e10, e11, e14⟩⟩⟩⟩⟩ := h
  exact ⟨fun v => [v0, v1, v2, 0, v4, v5, v6, v7, v8, v9].getD v 0, getD_bound (by simp [h0, h1, h2, h4, h5, h6, h7, h8, h9]), edge_fit e0, edge_fit e1, edge_fit e2, edge_fit e3, edge_fit e4, edge_fit e5, edge_fit e6, edge_fit e7, edge_fit e8, edge_fit e9, edge_fit e10, edge_fit e11, edge_fit e12, edge_fit e13, edge_fit e14, trivial⟩

end Seven.Tables.U_FourK4_6
