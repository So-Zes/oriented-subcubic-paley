module

public import Draft.Parts.Kernel.MapsObs

@[expose] public section

/-!
# Maps or members of the list: K4

`K4Table` of `Parts.Obst.TablesNeeded`: every orientation of every copy of K4, also with missing edges, has a map
or contains a member of the list.  The 729 digit vectors are checked at once in `chk`, as bits of numbers: 76
labellings `L` (vertex `i` gets the label `f[i]`), and the 24 smallest arc sets without a map, each a renamed copy
`(k, p)` of one of the 1 members `Cs[k]` of the list proven on the numbers (`c k`).
-/
namespace Seven.Tables.O_K4
open Seven Seven.Tables

def L : List (List ℕ) :=
  [[0, 1, 2, 3], [0, 3, 6, 2], [0, 1, 3, 2], [0, 3, 2, 6], [0, 1, 2, 4], [0, 1, 4, 3], [0, 3, 5, 6], [0, 3, 2, 4],
  [0, 1, 6, 3], [0, 3, 4, 2], [0, 1, 3, 6], [0, 3, 6, 5], [0, 1, 6, 4], [0, 1, 5, 2], [0, 3, 4, 5], [0, 1, 4, 2],
  [0, 3, 5, 4], [0, 3, 6, 1], [0, 1, 4, 6], [0, 3, 1, 6], [0, 1, 2, 5], [0, 1, 3, 4], [0, 3, 1, 4], [0, 3, 4, 1],
  [0, 1, 2, 6], [0, 1, 3, 5], [0, 1, 6, 2], [0, 3, 1, 2], [0, 3, 1, 5], [0, 3, 5, 1], [0, 1, 5, 3], [0, 0, 1, 2],
  [0, 0, 3, 5], [0, 1, 0, 2], [0, 1, 1, 4], [0, 1, 4, 5], [0, 1, 5, 4], [0, 1, 5, 6], [0, 1, 6, 5], [0, 3, 0, 5],
  [0, 3, 2, 1], [0, 3, 2, 5], [0, 3, 3, 4], [0, 3, 4, 6], [0, 3, 5, 2], [0, 3, 6, 4], [0, 0, 1, 4], [0, 0, 1, 6],
  [0, 0, 3, 4], [0, 0, 3, 6], [0, 1, 0, 4], [0, 1, 0, 6], [0, 1, 1, 2], [0, 1, 1, 6], [0, 1, 2, 0], [0, 1, 2, 1],
  [0, 1, 2, 2], [0, 1, 4, 0], [0, 1, 4, 1], [0, 1, 4, 4], [0, 1, 6, 0], [0, 1, 6, 1], [0, 1, 6, 6], [0, 3, 0, 4],
  [0, 3, 0, 6], [0, 3, 3, 5], [0, 3, 3, 6], [0, 3, 4, 0], [0, 3, 4, 3], [0, 3, 4, 4], [0, 3, 5, 0], [0, 3, 5, 3],
  [0, 3, 5, 5], [0, 3, 6, 0], [0, 3, 6, 3], [0, 3, 6, 6]]

def Cs : List (List (ℕ × ℕ)) :=
  [[(0, 1), (2, 0), (2, 1), (0, 3), (1, 3), (2, 3)]]

def P : List (ℕ × List ℕ) :=
  [(0, [1, 2, 0, 3]), (0, [1, 3, 0, 2]), (0, [3, 1, 0, 2]), (0, [2, 1, 0, 3]),
  (0, [2, 3, 0, 1]), (0, [3, 2, 0, 1]), (0, [0, 1, 3, 2]), (0, [0, 2, 3, 1]),
  (0, [0, 1, 2, 3]), (0, [0, 3, 2, 1]), (0, [3, 0, 2, 1]), (0, [2, 0, 3, 1]),
  (0, [0, 2, 1, 3]), (0, [0, 3, 1, 2]), (0, [3, 0, 1, 2]), (0, [1, 0, 3, 2]),
  (0, [2, 0, 1, 3]), (0, [1, 0, 2, 3]), (0, [2, 3, 1, 0]), (0, [3, 2, 1, 0]),
  (0, [1, 2, 3, 0]), (0, [1, 3, 2, 0]), (0, [3, 1, 2, 0]), (0, [2, 1, 3, 0])]

theorem c0 : Obstruction ([(0, 1), (2, 0), (2, 1), (0, 3), (1, 3), (2, 3)] : List (ℕ × ℕ)).toFinset := by
  have h : Obstruction (({(0, 1)} : Finset (ℕ × ℕ)) ∪ {(2, 0), (2, 1), (0, 3), (1, 3), (2, 3)}) :=
    Obstruction.chain (Forces.alpha (x := 0) (y := 1) (by decide +kernel))
      (Forces.gamma (x := 0) (y := 1) (s := 2) (t := 3) (by decide +kernel)) (by decide +kernel)
  rwa [(by decide +kernel : (({(0, 1)} : Finset (ℕ × ℕ)) ∪ {(2, 0), (2, 1), (0, 3), (1, 3), (2, 3)}) =
    ([(0, 1), (2, 0), (2, 1), (0, 3), (1, 3), (2, 3)] : List (ℕ × ℕ)).toFinset)] at h

theorem hC : ∀ C ∈ Cs, Obstruction C.toFinset :=
  List.forall_mem_cons.2 ⟨c0, List.forall_mem_nil _⟩

theorem chk : (allM edgesK4.length &&& coverT edgesK4 L (canT Cs P)) = allM edgesK4.length := by decide +kernel

end Seven.Tables.O_K4

namespace Seven.Tables

theorem k4Table : K4Table :=
  mapsOrObs_of (n := 4) (E := edgesK4) (by decide) O_K4.L (by decide +kernel) (canT O_K4.Cs O_K4.P)
    (obs_canT O_K4.hC (by decide +kernel)) (by decide +kernel) (by decide +kernel) O_K4.chk

end Seven.Tables
