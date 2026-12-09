module

public import Draft.Parts.Tables.U_CubeCube_0
public import Draft.Parts.Tables.U_CubeCube_1
public import Draft.Parts.Tables.U_CubeCube_2
public import Draft.Parts.Tables.U_CubeCube_3

@[expose] public section

/-!
# The three-sum of two cubes

Every orientation of the graph with 14 vertices and the 21 edges below has a map to the tournament.
The table is split into 4 parts by the directions of the edges 0, 1.
-/
namespace Seven.Tables.U_CubeCube
open Seven.Slice

/-- the edges -/
def E : List (Nat × Nat) := [(0, 2), (0, 4), (1, 2), (1, 5), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6), (7, 9), (7, 11), (8, 9), (8, 12), (9, 13), (10, 11), (10, 12), (11, 13), (12, 13), (0, 7), (1, 8), (3, 10)]

theorem universal : Universal E := by
  intro o
  cases h0 : o 0 <;> cases h1 : o 1
  · exact U_CubeCube_0.part o h0 h1
  · exact U_CubeCube_1.part o h0 h1
  · exact U_CubeCube_2.part o h0 h1
  · exact U_CubeCube_3.part o h0 h1

end Seven.Tables.U_CubeCube
