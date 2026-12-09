module

public import Draft.Parts.Kernel.Slice

@[expose] public section

/-!
# The three-sum of K3,3 and the cube

Every orientation of the graph with 12 vertices and the 18 edges below has a map to the tournament.
Bit slicing over all 2^18 orientations at once (estimated cost 338312).
-/
namespace Seven.Tables.U_K33Cube
open Seven.Slice

/-- the edges -/
def E : List (Nat × Nat) := [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (5, 7), (5, 9), (6, 7), (6, 10), (7, 11), (8, 9), (8, 10), (9, 11), (10, 11), (2, 5), (3, 6), (4, 8)]

/-- the check, over an abstract algebra -/
def prog {α : Type} (A : Alg α) : α :=
  (A.ex fun v2 => (A.when (mem 66 v2) (A.and (edge A 0 v2 0) (A.ex fun v6 => (A.ex fun v8 => (A.and (A.ex fun v1 => (A.and (edge A v1 v2 3) (A.and (A.ex fun v3 => (A.and (edge A 0 v3 1) (A.and (edge A v1 v3 4) (edge A v3 v6 16)))) (A.ex fun v4 => (A.and (edge A 0 v4 2) (A.and (edge A v1 v4 5) (edge A v4 v8 17))))))) (A.ex fun v11 => (A.and (A.ex fun v5 => (A.and (edge A v2 v5 15) (A.and (A.ex fun v7 => (A.and (edge A v5 v7 6) (A.and (edge A v6 v7 8) (edge A v7 v11 10)))) (A.ex fun v9 => (A.and (edge A v5 v9 7) (A.and (edge A v8 v9 11) (edge A v9 v11 13))))))) (A.ex fun v10 => (A.and (edge A v6 v10 9) (A.and (edge A v8 v10 12) (edge A v10 v11 14))))))))))))

set_option maxRecDepth 100000 in
theorem ok : Nat.beq (prog (num (List.replicate 18 2))) (ones (List.replicate 18 2)) = true := by decide +kernel

theorem universal : Universal E := by
  intro o
  have h := use ok (ok_two o 18) (P := prog (sem fun j => (o j).toNat)) (by unfold prog; slice_rel (ok_two o 18))
  obtain ⟨v2, h2, _, e0, ⟨v6, h6, ⟨v8, h8, ⟨v1, h1, e3, ⟨v3, h3, e1, e4, e16⟩, ⟨v4, h4, e2, e5, e17⟩⟩, ⟨v11, h11, ⟨v5, h5, e15, ⟨v7, h7, e6, e8, e10⟩, ⟨v9, h9, e7, e11, e13⟩⟩, ⟨v10, h10, e9, e12, e14⟩⟩⟩⟩⟩ := h
  exact ⟨fun v => [0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11].getD v 0, getD_bound (by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]), edge_fit e0, edge_fit e1, edge_fit e2, edge_fit e3, edge_fit e4, edge_fit e5, edge_fit e6, edge_fit e7, edge_fit e8, edge_fit e9, edge_fit e10, edge_fit e11, edge_fit e12, edge_fit e13, edge_fit e14, edge_fit e15, edge_fit e16, edge_fit e17, trivial⟩

end Seven.Tables.U_K33Cube
