module

public import Draft.Core.GateRowsData.BicliqueRectangle13Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F13

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x1963cd6469320fc7817, 0x1a23e194a93a9602207, 0x199c71e0a23c1a06c0e, 0x19d419e4b8328f86c0c,
   0x1a2c4df4f24a994880d, 0x196471aea04f200aa2d, 0x35485b3d6ea33394c2e01, 0x34d91bf5aaaa400dc4804]

def area8 : Nat := 0x4000004000001000000000400000000000000000000000000010000040400030008a0400000040010004440000000000

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x34880ba5586a200f85204, 0x34496405d6aa329843800, 0x32c80b8986c2399540a01, 0x34ea63e9cca43c8f00602,
   0x3398a3292a79389545c08, 0x34189b3d6a8a399540803, 0x34b9d441e4b7321001801, 0x355a23d9d6ae388d8380e]

def area9 : Nat := 0x1000000000000000010000000000000000010810000002080108100c00000000820320500000042020000000000000

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

def hubs10 : List Nat :=
  [0x333843756491439546013]

def area10 : Nat := 0x1

theorem checked10 : Covered area10 :=
  Masks.Cover.packed hubs10 (by decide +kernel)

end Seven.GateStar.Joint.F13
