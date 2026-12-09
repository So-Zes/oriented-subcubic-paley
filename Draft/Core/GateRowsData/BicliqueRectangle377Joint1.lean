module

public import Draft.Core.GateRowsData.BicliqueRectangle377Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F377

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x3558039d4e7a318a81401, 0x3448b320f063228982a04, 0x33f9544db86e321705204, 0x34595459d2c0350a44005,
   0x32f88bcdd665318542810, 0x34880b75a2b8329003408, 0x34690419e2d4350d85220, 0x33f80b518e6a3394c5a22]

def area8 : Nat := 0x40010000840000000000040000020840000000000100200040120000000000000000050140001000000

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x3479a3e5b4a4449acb632]

def area9 : Nat := 0x10000000000000000000000000000000000000000000000000

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

end Seven.GateStar.Joint.F377
