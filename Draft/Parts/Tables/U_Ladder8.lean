module

public import Draft.Parts.Kernel.Slice

@[expose] public section

/-!
# The cycle of length 8 with its four long diagonals

Every orientation of the graph with 8 vertices and the 12 edges below has a map to the tournament.
Bit slicing over all 2^12 orientations at once (estimated cost 26868).
-/
namespace Seven.Tables.U_Ladder8
open Seven.Slice

/-- the edges -/
def E : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0), (0, 4), (1, 5), (2, 6), (3, 7)]

/-- the check, over an abstract algebra -/
def prog {α : Type} (A : Alg α) : α :=
  (A.ex fun v1 => (A.when (mem 66 v1) (A.and (edge A 0 v1 0) (A.ex fun v3 => (A.ex fun v6 => (A.and (A.ex fun v2 => (A.and (edge A v1 v2 1) (A.and (edge A v2 v3 2) (edge A v2 v6 10)))) (A.and (A.ex fun v4 => (A.and (edge A v3 v4 3) (A.and (edge A 0 v4 8) (A.ex fun v5 => (A.and (edge A v4 v5 4) (A.and (edge A v5 v6 5) (edge A v1 v5 9))))))) (A.ex fun v7 => (A.and (edge A v6 v7 6) (A.and (edge A v7 0 7) (edge A v3 v7 11)))))))))))

set_option maxRecDepth 100000 in
theorem ok : Nat.beq (prog (num (List.replicate 12 2))) (ones (List.replicate 12 2)) = true := by decide +kernel

theorem universal : Universal E := by
  intro o
  have h := use ok (ok_two o 12) (P := prog (sem fun j => (o j).toNat)) (by unfold prog; slice_rel (ok_two o 12))
  obtain ⟨v1, h1, _, e0, ⟨v3, h3, ⟨v6, h6, ⟨v2, h2, e1, e2, e10⟩, ⟨v4, h4, e3, e8, ⟨v5, h5, e4, e5, e9⟩⟩, ⟨v7, h7, e6, e7, e11⟩⟩⟩⟩ := h
  exact ⟨fun v => [0, v1, v2, v3, v4, v5, v6, v7].getD v 0, getD_bound (by simp [h1, h2, h3, h4, h5, h6, h7]), edge_fit e0, edge_fit e1, edge_fit e2, edge_fit e3, edge_fit e4, edge_fit e5, edge_fit e6, edge_fit e7, edge_fit e8, edge_fit e9, edge_fit e10, edge_fit e11, trivial⟩

end Seven.Tables.U_Ladder8
