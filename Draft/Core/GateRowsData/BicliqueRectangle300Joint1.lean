module

public import Draft.Core.GateRowsData.BicliqueRectangle300Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F300

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x1a6c09c6aa3a9806e18, 0x19cb89526a338dc5c29, 0x1aaccdf2d2649e07426, 0x1a549238e43899c7c17,
   0x1883958ebf419c4b23c, 0x3558ab99c2c4511a49232, 0x33a71b2954691a8bc4011, 0x33a71369547e1e0bc0802]

def area8 : Nat := 0x4100040028802080010400000000828000040000000001040009101040040000001080001000002000000200000002001

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x3448cbd1ac9d1d8d83602, 0x3548b39594a23d1ac4c01, 0x34d90acd6475250dc300d, 0x35297c6d9274270e83601,
   0x33999469e4aa3794c5c01]

def area9 : Nat := 0x80050010000400080400010040000000000000100180040000000000000000800080000000000000000200000000000000

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

end Seven.GateStar.Joint.F300
