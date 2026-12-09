module

public import Draft.Core.GateRowsData.BicliqueRectangle290Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F290

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x335974aa18fd7335d7030, 0x347803b94e89311385005, 0x3447fb594e772e8c46006, 0x3237eb5178672987c3005,
   0x34063add466e288c01a03, 0x3476226d0a71308803007, 0x3367fb89b28a188c01c08, 0x3156e29cc45b1e0a03810]

def area8 : Nat := 0x480060200014061088200000000000000000000000000000000080002008900000000000080020000000000000020000

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x3236a32978b3371943010, 0x31572a24e6623091c5008, 0x33675b70ec5d1e8c46020, 0x3268039daeb03c9d86002]

def area9 : Nat := 0x800000020000000800000020080020080000c1000000200000000000000800000000000000002000000000000000000000

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

end Seven.GateStar.Joint.F290
