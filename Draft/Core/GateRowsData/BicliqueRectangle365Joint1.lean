module

public import Draft.Core.GateRowsData.BicliqueRectangle365Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F365

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x1a93116074379504818, 0x1953f5ae92268b04e18, 0x1953f5a892401645c18, 0x1a64913a95351446028,
   0x1a33e9b88a311388a24, 0x19b401d8b0381946230, 0x1aa369ae95429bc6c18, 0x1a13f5ac8a309544217]

def area8 : Nat := 0x910000000043000010240000000000002000000000000000000000000000000001004000000000000200000000000

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x17e371468a3c9385c0a, 0x18abe9b4a4311748c28, 0x1a33c9b8a1359844814, 0x19fc89bec1519bcaa28,
   0x1a43fdd6d7428c45e2e, 0x1aa51d88aa511bcb249, 0x197415d4c85f21d0661, 0x19ac95c6dc67a55143c]

def area9 : Nat := 0x214000000048b000000004280000000000000000000000080000000000084e00000000000000000000000000000000400

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

def hubs10 : List Nat :=
  [0x34a86c05769e492044010, 0x3489ccba1edc61a1c4010, 0x34e8a41602dd601844008, 0x33a6bb1d668a439705a02,
   0x34ca3405a88a328c86008, 0x3466ab298487371948018, 0x32e95415b8ca5f228c23e, 0x34c9abd1be803c944220c]

def area10 : Nat := 0x200080001040112c0010000000012040b000000940218005

theorem checked10 : Covered area10 :=
  Masks.Cover.packed hubs10 (by decide +kernel)

def hubs11 : List Nat :=
  [0x313883c99e6a301644411, 0x2d461279107a2a900440c, 0x3167b3518ec05e2287c20, 0x2e66d2a136852e8b84811,
   0x3407eb558eba4914c6017, 0x35285b95466f328f05a28, 0x33693455fae74e9846828, 0x3368ebc990c457aa51450]

def area11 : Nat := 0x2000000000000000040000001040020000100000000000000008080000000002000000000000

theorem checked11 : Covered area11 :=
  Masks.Cover.packed hubs11 (by decide +kernel)

def hubs12 : List Nat :=
  [0x34d903d1cadc642550645, 0x3429d401b892451848239, 0x6914685b954673148441808]

def area12 : Nat := 0x800000000000000000000000200000000000000000000000100

theorem checked12 : Covered area12 :=
  Masks.Cover.packed hubs12 (by decide +kernel)

end Seven.GateStar.Joint.F365
