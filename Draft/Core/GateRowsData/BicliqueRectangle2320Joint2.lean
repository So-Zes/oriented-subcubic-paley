module

public import Draft.Core.GateRowsData.BicliqueRectangle2320Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2320

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0xd4a10f679389608a1d8800800, 0xd4e672583b9136722a8e80400, 0xcfa4b1c7932964722a8880c00, 0xd5a0eee722ed5a792a8700a00,
   0xd4e6719723391c73208e04800, 0xd3a31087e391468d3a0f84800, 0xcce10f27238d648d451507200, 0xd32591e7a3911c751c8441804]

def area8 : Nat := 0x89000d040060000000000000010000800000000000000000

theorem checked8 : Covered area8 :=
  Masks.Cover.product (Masks.Product.column 343) hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0xcfa3ae4612c1428e2a11c5c07, 0xd32852f92bad568e3b8e4480e, 0xd5a21077e3b9d6bb3911c3817, 0xd3a552475ac0e45d228e43810,
   0xd025f1975b89648e3a0f07215, 0xcce450775b8554723891c782a, 0xd5210e4712f1608e3891c7423, 0x3338f3c960752a100742a080300800]

def area9 : Nat := 0x4a00000000000000000000000000000090c008400000

theorem checked9 : Covered area9 :=
  Masks.Cover.product (Masks.Product.column 343) hubs9 (by decide +kernel)

end Seven.GateStar.Joint.F2320
