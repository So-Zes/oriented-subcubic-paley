module

public import Draft.Core.GateRowsData.BicliqueRectangle281Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F281

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x1a9d46651c63ab0ea22, 0x196461c6e1642a8ea2e, 0x1aac79c4ac398ec0c04, 0x1a446dc4a83b1747a2e,
   0x19944de8a93b0ec4804, 0x1a9cca38e5501f05c02, 0x1a83fdf4e5571d04e02, 0x1a93f1d8a9541d86a01]

def area8 : Nat := 0x80000003003c00000000000000000000000000000012000000000000000040008004020000000000000000000004010000

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x199469aac25b9e4a601, 0x347803b988a74518c4c01, 0x34f913959ea91d8880801, 0x3547b395547635990aa3a]

def area9 : Nat := 0x8010000000000041000000000000000000000000044110010000000000000000001100610000000000000001040000000

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

end Seven.GateStar.Joint.F281
