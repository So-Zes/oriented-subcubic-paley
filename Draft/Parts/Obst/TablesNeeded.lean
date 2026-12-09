module

public import Draft.Parts.Basic

@[expose] public section

/-!
# Finite tables used by the proof of Theorem S (statements only)

The same conventions as `Parts.Tables.Interface`: a graph is a list of edges on `0, …, n - 1`, a copy of it in
an arc set is a map injective below `n` such that every arc is an edge of the list in one direction.

* `MapsOrObs n E`: every orientation of every copy has a map or contains a member of the list.
* `K4Table`, `PrismTable`: the cubic graphs of order four and six with a triangle (the base of the cubic case
  that is not cyclically four-edge-connected, and of the triangle contraction).
* `K33Table`: the cyclically four-edge-connected cubic graph of order six (the base of the cubic case below
  order eight).  Some orientations of it have no map, so this is also a `MapsOrObs` statement.
* `Chain3Table`: the cubic graph of order eight with two triangles (a triangle summed with the prism).
* The three-sums with a cube on one side are `Tables.ThreeSumUniversal`.
-/
namespace Seven.Tables

/-- every orientation of every copy of the graph has a map or contains a member of the list -/
def MapsOrObs (n : ℕ) (E : List (ℕ × ℕ)) : Prop :=
  ∀ {V : Type} [DecidableEq V] (A : Finset (V × V)) (g : ℕ → V), Oriented A →
    (∀ a b, a < n → b < n → g a = g b → a = b) →
    (∀ x ∈ A, ∃ e ∈ E, x = (g e.1, g e.2) ∨ x = (g e.2, g e.1)) → Maps A ∨ ∃ S ⊆ A, Obstruction S

def edgesK4 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
/-- two triangles 0 1 2 and 3 4 5 joined by 0 3, 1 4, 2 5 -/
def edgesPrism : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
/-- the complete bipartite graph with sides 0 1 2 and 3 4 5 -/
def edgesK33 : List (ℕ × ℕ) := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]

def K4Table : Prop := MapsOrObs 4 edgesK4
def PrismTable : Prop := MapsOrObs 6 edgesPrism
def K33Table : Prop := MapsOrObs 6 edgesK33

/-- the cubic graph of order eight with two triangles 0 1 2 and 5 6 7 (the underlying graph of the third sporadic
list): a triangle summed with the prism -/
def edgesChain3 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 5), (3, 4), (3, 6), (4, 7), (5, 6), (5, 7), (6, 7)]

def Chain3Table : Prop := MapsOrObs 8 edgesChain3

end Seven.Tables
