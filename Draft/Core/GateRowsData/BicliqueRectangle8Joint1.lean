module

public import Draft.Core.GateRowsData.BicliqueRectangle8Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F8

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x32e89bd1747c389704017, 0x33c82bc5c49e439645c08, 0x32e89b1d1455220ec5c10, 0x33c873d1d8a64099c6e24,
   0x3148131d76802c910762e, 0x3547b2a9428c451401600, 0x34e9e481f6b355244b410, 0x2f8762bd28923a918300f]

def area8 : Nat := 0x200000000000000000000000001140000080000000000000000000000000000000084140000962428

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x303762a52450248781607, 0x34c9628d0264250a44008, 0x2fd74b092c44190b44010, 0x34b9ac8632e46fa608820,
   0x2f579b8196a73c0d0420b, 0x31b6d3294e8e418d02c0b, 0x319632c942922a140620b, 0x347793b154683195c820f]

def area9 : Nat := 0x24000010800208000010000040000000280001000000000000000000000c000000000000000000001080000

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

def hubs10 : List Nat :=
  [0x33d7dbc9d8d14c1445c24, 0x35482aed025126124520d]

def area10 : Nat := 0x40000001000000000000000000000000000000

theorem checked10 : Covered area10 :=
  Masks.Cover.packed hubs10 (by decide +kernel)

end Seven.GateStar.Joint.F8
