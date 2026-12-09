module

public import Draft.Parts.Kernel.Slice

@[expose] public section

/-!
# A graph of order 10 at the end of the theta case (hubs 0, 1; paths 0 2 1, 0 3 4 1, 0 5 6 1; y = 7 adjacent to 3 and 6; s = 8 adjacent to 2 and y; t = 9 adjacent to s, 4, 5)

Every orientation of the graph with 10 vertices and the 15 edges below has a map to the tournament.
Bit slicing over all 2^15 orientations at once (estimated cost 301954).
-/
namespace Seven.Tables.U_Theta10b
open Seven.Slice

/-- the edges -/
def E : List (Nat × Nat) := [(0, 2), (2, 1), (0, 3), (3, 4), (4, 1), (0, 5), (5, 6), (6, 1), (3, 7), (6, 7), (8, 2), (8, 7), (9, 8), (9, 4), (9, 5)]

/-- the check, over an abstract algebra -/
def prog {α : Type} (A : Alg α) : α :=
  (A.ex fun v2 => (A.when (mem 66 v2) (A.and (edge A 0 v2 0) (A.ex fun v4 => (A.ex fun v6 => (A.and (A.ex fun v1 => (A.and (edge A v2 v1 1) (A.and (edge A v4 v1 4) (edge A v6 v1 7)))) (A.ex fun v7 => (A.and (edge A v6 v7 9) (A.and (A.ex fun v3 => (A.and (edge A 0 v3 2) (A.and (edge A v3 v4 3) (edge A v3 v7 8)))) (A.ex fun v9 => (A.and (edge A v9 v4 13) (A.and (A.ex fun v5 => (A.and (edge A 0 v5 5) (A.and (edge A v5 v6 6) (edge A v9 v5 14)))) (A.ex fun v8 => (A.and (edge A v8 v2 10) (A.and (edge A v8 v7 11) (edge A v9 v8 12))))))))))))))))

set_option maxRecDepth 100000 in
theorem ok : Nat.beq (prog (num (List.replicate 15 2))) (ones (List.replicate 15 2)) = true := by decide +kernel

theorem universal : Universal E := by
  intro o
  have h := use ok (ok_two o 15) (P := prog (sem fun j => (o j).toNat)) (by unfold prog; slice_rel (ok_two o 15))
  obtain ⟨v2, h2, _, e0, ⟨v4, h4, ⟨v6, h6, ⟨v1, h1, e1, e4, e7⟩, ⟨v7, h7, e9, ⟨v3, h3, e2, e3, e8⟩, ⟨v9, h9, e13, ⟨v5, h5, e5, e6, e14⟩, ⟨v8, h8, e10, e11, e12⟩⟩⟩⟩⟩⟩ := h
  exact ⟨fun v => [0, v1, v2, v3, v4, v5, v6, v7, v8, v9].getD v 0, getD_bound (by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]), edge_fit e0, edge_fit e1, edge_fit e2, edge_fit e3, edge_fit e4, edge_fit e5, edge_fit e6, edge_fit e7, edge_fit e8, edge_fit e9, edge_fit e10, edge_fit e11, edge_fit e12, edge_fit e13, edge_fit e14, trivial⟩

end Seven.Tables.U_Theta10b
