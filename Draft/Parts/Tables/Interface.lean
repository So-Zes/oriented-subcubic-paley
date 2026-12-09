module

public import Draft.Parts.Basic

@[expose] public section

/-!
# Statements of the finite tables

Each statement is a proposition about arc sets in the language of `Parts.Basic`; the tables prove them in
`Parts.Tables.Base`.  A graph is given by a list of edges on the numbers below `n`; a *copy* of it in an arc set
`A` is a map `g` from the numbers to the vertices which is injective below `n` and such that every arc of `A`
is an edge of the list in one of its two directions.
-/
namespace Seven.Tables

/-- every orientation of every copy of the graph with the edges `E` on `0, …, n - 1` has a map -/
def Universal (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  ∀ {V : Type} [DecidableEq V] (A : Finset (V × V)) (g : ℕ → V), Oriented A →
    (∀ a b, a < n → b < n → g a = g b → a = b) →
    (∀ x ∈ A, ∃ e ∈ E, x = (g e.1, g e.2) ∨ x = (g e.2, g e.1)) → Maps A

/-- the 8-cycle with its four long diagonals (the graph M of the base) -/
def edgesM : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0), (0, 4), (1, 5), (2, 6), (3, 7)]

/-- the first graph of order 10 at the end of the theta case: hubs 0, 1, paths 0 2 1, 0 3 4 1, 0 5 6 1,
`y = 7` adjacent to 3 and 6, `s = 8` adjacent to 4 and 5, `t = 9` adjacent to s, 2, y -/
def edgesTheta10a : List (ℕ × ℕ) :=
  [(0, 2), (2, 1), (0, 3), (3, 4), (4, 1), (0, 5), (5, 6), (6, 1), (3, 7), (6, 7), (8, 4), (8, 5), (9, 8), (9, 2), (9, 7)]

/-- the second graph: `s = 8` adjacent to 2 and y, `t = 9` adjacent to s, 4, 5 -/
def edgesTheta10b : List (ℕ × ℕ) :=
  [(0, 2), (2, 1), (0, 3), (3, 4), (4, 1), (0, 5), (5, 6), (6, 1), (3, 7), (6, 7), (8, 2), (8, 7), (9, 8), (9, 4), (9, 5)]

/-- all orientations of M have a map -/
def MUniversal : Prop := Universal 8 edgesM
/-- all orientations of the two graphs of order 10 have a map -/
def Theta10Universal : Prop := Universal 10 edgesTheta10a ∧ Universal 10 edgesTheta10b

/-! ## Three-sums

The three-sum of two graphs: delete a vertex in each and join the three former neighbours by a matching. For K4,
K3,3 and the cube the result does not depend on the choices (the stabilizer of a vertex permutes its three
neighbours arbitrarily). The vertices of the first graph come first. -/

/-- K4 (triangle 0 1 2) and K3,3 (3, 4 and 5, 6, 7), matching 0 5, 1 6, 2 7 -/
def edgesK4K33 : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (0, 5), (1, 6), (2, 7)]

/-- K4 (triangle 0 1 2) and the cube minus a vertex (3 … 9), matching 0 3, 1 4, 2 6 -/
def edgesK4Cube : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (3, 5), (3, 7), (4, 5), (4, 8), (5, 9), (6, 7), (6, 8), (7, 9), (8, 9), (0, 3), (1, 4), (2, 6)]

/-- K3,3 minus a vertex (0 … 4) and the cube minus a vertex (5 … 11), matching 2 5, 3 6, 4 8 -/
def edgesK33Cube : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (5, 7), (5, 9), (6, 7), (6, 10), (7, 11), (8, 9), (8, 10), (9, 11), (10, 11), (2, 5), (3, 6), (4, 8)]

/-- two cubes minus a vertex (0 … 6 and 7 … 13), matching 0 7, 1 8, 3 10 -/
def edgesCubeCube : List (ℕ × ℕ) := [(0, 2), (0, 4), (1, 2), (1, 5), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6), (7, 9), (7, 11), (8, 9), (8, 12), (9, 13), (10, 11), (10, 12), (11, 13), (12, 13), (0, 7), (1, 8), (3, 10)]

/-- the chain of three K4 (order 8) summed with K4 (triangle 7 8 9) at each of its eight vertices -/
def edgesFourK4 : List (List (ℕ × ℕ)) :=
  [[(0, 1), (4, 5), (4, 6), (5, 6), (0, 3), (2, 3), (2, 5), (3, 6), (1, 4), (7, 8), (7, 9), (8, 9), (0, 7), (1, 8), (2, 9)],
   [(0, 1), (4, 5), (4, 6), (5, 6), (0, 2), (2, 3), (2, 5), (3, 6), (1, 4), (7, 8), (7, 9), (8, 9), (0, 7), (1, 8), (3, 9)],
   [(0, 1), (4, 5), (4, 6), (5, 6), (0, 2), (1, 3), (2, 3), (2, 5), (3, 6), (7, 8), (7, 9), (8, 9), (0, 7), (1, 8), (4, 9)],
   [(0, 1), (0, 2), (1, 2), (4, 5), (4, 6), (5, 6), (1, 3), (3, 6), (2, 4), (7, 8), (7, 9), (8, 9), (0, 7), (3, 8), (5, 9)],
   [(0, 1), (0, 2), (1, 2), (4, 5), (4, 6), (5, 6), (0, 3), (3, 5), (2, 4), (7, 8), (7, 9), (8, 9), (1, 7), (3, 8), (6, 9)],
   [(0, 1), (0, 2), (1, 2), (5, 6), (0, 3), (1, 4), (3, 4), (3, 5), (4, 6), (7, 8), (7, 9), (8, 9), (5, 7), (6, 8), (2, 9)],
   [(0, 1), (0, 2), (1, 2), (5, 6), (0, 3), (1, 4), (3, 4), (4, 6), (2, 5), (7, 8), (7, 9), (8, 9), (5, 7), (6, 8), (3, 9)],
   [(0, 1), (0, 2), (1, 2), (5, 6), (0, 3), (1, 4), (3, 4), (3, 6), (2, 5), (7, 8), (7, 9), (8, 9), (5, 7), (6, 8), (4, 9)]]

/-- all orientations of the three-sums K4 ⊕ K3,3, K4 ⊕ cube, K3,3 ⊕ cube, cube ⊕ cube and of the graphs made of
four K4 have a map -/
def ThreeSumUniversal : Prop :=
  Universal 8 edgesK4K33 ∧ Universal 10 edgesK4Cube ∧ Universal 12 edgesK33Cube ∧ Universal 14 edgesCubeCube ∧
    ∀ E ∈ edgesFourK4, Universal 10 E

end Seven.Tables
