module

public import Draft.Core.GateRowsData.BicliqueRectangle226Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F226

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x3478c40de4ce4d9f43c0f, 0x3538833d3092390903013, 0x34c7dab500491c8b8500d, 0x32991b51a2b7419646010,
   0x34d9ac957264299104001, 0x32a843d12481399542e05, 0x31853a6906781a0b01608, 0x35488bb14e4e238d02e0f]

def area8 : Nat := 0x4000000000012000000000480000080240040008020000002000000280004270000000008ca0080000240000

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x32e74b1d4c91408dc642e, 0x32b81bd1b4a94aa08ae3f, 0x3457db95a2c1441002e06, 0x34781bd1548e2b8581607,
   0x3469ec09faea51a348836]

def area9 : Nat := 0x20000002000800000400000040000000000000000000028020000000300040800000000200000402000000000000000080

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

end Seven.GateStar.Joint.F226
