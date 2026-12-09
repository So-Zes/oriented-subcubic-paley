module

public import Draft.Core.PairTable

@[expose] public section

/-! # Numbering, directed edges and thin tips of the thirteen elementary gates -/

namespace Seven.GateCore

open PairTable

abbrev Tag := Fin 13

def arcs : Tag → List Edge := ![
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)], -- K4
  [(0,2),(0,3),(1,2),(1,3),(0,1),(2,4),(4,3)], -- alpha1beta
  [(2,0),(2,1),(0,3),(1,3),(2,3),(0,4),(4,1)], -- gamma0beta
  [(0,2),(0,3),(1,2),(1,3),(0,4),(4,1),(2,5),(5,3)], -- beta1beta
  [(0,1),(1,2),(0,2),(4,3),(5,4),(5,3),(3,0),(4,1),(5,2)], -- prism0
  [(1,0),(1,2),(2,0),(3,4),(5,4),(5,3),(0,3),(4,1),(5,2)], -- prism1
  [(1,0),(2,0),(2,1),(5,6),(5,7),(6,7),(3,0),(1,4),(4,3),(6,3),(7,4),(5,2)], -- doubleK4
  [(1,0),(0,2),(0,4),(1,3),(5,1),(2,3),(6,2),(7,3),(4,5),(6,4),(7,5),(7,6)], -- cube
  [(3,0),(0,4),(5,0),(1,3),(4,1),(5,1),(3,2),(4,2),(5,2)], -- K33_0
  [(0,3),(0,4),(5,0),(1,3),(4,1),(5,1),(3,2),(4,2),(5,2)], -- K33_1
  [(2,0),(3,0),(2,1),(3,1),(1,0),(4,2),(3,4)], -- alpha1betaRev
  [(0,1),(2,1),(0,2),(4,3),(4,5),(3,5),(3,0),(1,4),(2,5)], -- prism1Rev
  [(0,1),(0,2),(1,2),(6,5),(7,5),(7,6),(0,3),(4,1),(3,4),(3,6),(4,7),(2,5)]] -- doubleK4Rev

def numbers (j : Tag) := (arcs j).map fun e => (e.1.val,e.2.val)

def tips (j : Tag) := ((List.finRange 8).filter fun v => deg (arcs j).toFinset v=2).map Fin.val

end Seven.GateCore
