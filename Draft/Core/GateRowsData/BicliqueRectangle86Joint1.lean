module

public import Draft.Core.GateRowsData.BicliqueRectangle86Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F86

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x34b9143952a3419d8b428, 0x3547c3b1b8b0358d82802, 0x32e82b2158832d05c1a02, 0x32e923895c672d0902002,
   0x3468cc1570a93b190c006, 0x3407d3c566761e0441a02, 0x33292ba56679339303401, 0x31b7a3b12679228d41407]

def area8 : Nat := 0x8040000000000000040008000020000000802010840020088020008000000a0000008

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x2e76b2a5045d1e8702808, 0x3558e37160451e880200a, 0x32e89ba5829e3a968441a, 0x33f913b19ca341968220d,
   0x3459ec09f4f15e1f05c20, 0x32a9037d3c95419c49410]

def area9 : Nat := 0x240000000000000000000000000000008000000000080000028000000000000080000004000

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

end Seven.GateStar.Joint.F86
