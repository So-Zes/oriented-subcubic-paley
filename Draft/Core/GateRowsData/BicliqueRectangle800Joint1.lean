module

public import Draft.Core.GateRowsData.BicliqueRectangle800Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F800

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs12 : List Nat :=
  [0xd4239126698c4206, 0xcc612e7390843807, 0xca1e6cc381681a00, 0xca19ead42178a800,
   0xca2307f240f06001, 0xce23cde3f8e81409, 0xd4226ed4b10c3411, 0xd55ece7679ec6009,
   0xd49ca8b230500800, 0xd4212ef4a9ec4200, 0xbd9e8ad5292c860a, 0xd4e8695479fcb214]

def area12 : Nat := 0x210920902200c008040000908000000004008000000b08000000000000000000000000000000000000000000000000000004200000000008000036008e00000000000002014800000000000000000000002800400390000000012002048400000000

theorem checked12 : Covered area12 :=
  Masks.Cover.packed hubs12 (by decide +kernel)

def hubs13 : List Nat :=
  [0xcaa3cfe76b34f421]

def area13 : Nat := 0x2000000000000020000000000000000000820000

theorem checked13 : Covered area13 :=
  Masks.Cover.packed hubs13 (by decide +kernel)

end Seven.GateStar.Joint.F800
