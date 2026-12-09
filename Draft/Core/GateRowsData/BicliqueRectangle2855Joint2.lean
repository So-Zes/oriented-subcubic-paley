module

public import Draft.Core.GateRowsData.BicliqueRectangle2855Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2855

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0xd1634e760a90ec6d1c8c02a0e, 0xcfe1ee4712e53673359005416, 0xd5641167035170741c8541c0a, 0xcca37026b30d769d411c89e2a,
   0xcfe75087238980bb359688c28, 0xd3e7d208b359648c3e0f07218, 0xd2202ec6faad046b208f0582a, 0xd469d0d7eb91a8cc60a987623]

def area8 : Nat := 0x60c400000020140000000290140800004480070c0000012802000000000a0218200001010004000008e880

theorem checked8 : Covered area8 :=
  Masks.Cover.product (Masks.Product.column 343) hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0xd3e4ae771b053a721c89c3815, 0xd466d1673b00e26d1c8a02a0e, 0xd22410f7234d5876380e84607, 0xd3e7d0172b7d3a823910c5407,
   0xd3e04e06b2cd5872271245407, 0xd465d0f72299246b270e0460e, 0xd163505763598070358e43815, 0xcda02e26b335808a1c89c2a0e]

def area9 : Nat := 0x60800000002010200080008000000020000001890000003000008002000000302000400001010001001000

theorem checked9 : Covered area9 :=
  Masks.Cover.product (Masks.Product.column 343) hubs9 (by decide +kernel)

def hubs10 : List Nat :=
  [0xd164b016b3016a8a1d8e42c15]

def area10 : Nat := 0x4000000000000000000000000000000000000400000000000000000000000100000000000004000

theorem checked10 : Covered area10 :=
  Masks.Cover.product (Masks.Product.column 343) hubs10 (by decide +kernel)

end Seven.GateStar.Joint.F2855
