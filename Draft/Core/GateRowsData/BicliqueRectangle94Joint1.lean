module

public import Draft.Core.GateRowsData.BicliqueRectangle94Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F94

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x34c84391beba401808a04, 0x3468d37d9095441003e08, 0x34f903f5d2c853200c002, 0x32a8b37d3a6028068200d,
   0x34f85b214680389806422, 0x3398637d8064288c81004, 0x32d7b359546f1b0882c02, 0x301792751276269242c07]

def area8 : Nat := 0x2000000000000000000040000002000000000000000000010804820000008000280a00000000020001002000000001a8

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x32e95459bea0439002e08, 0x34280b593a8e3b0fc4016]

def area9 : Nat := 0x82000000202000000000000000000020000000000000000000000000000000000000000000000

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

end Seven.GateStar.Joint.F94
