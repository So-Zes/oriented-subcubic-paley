module

public import Draft.Core.GateRowsData.BicliqueRectangle2320Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2320

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs4 : List Nat :=
  [0xd463af270aa90480228e81c07, 0xd5234cf662ad06742a8e8380e, 0xd5a32e1672b0f274209003807, 0xcba491e75aad244e24914500e,
   0xd5a0aec5cab524833591c3818, 0xd4e831d763599cb3471246007, 0x199c4df4f46a2c90e611c8380e01, 0x6ad1b83b2160aa3c9544000]

def area4 : Nat := 0xd80000000000000000000008000000001092123050300

theorem checked4 : Covered area4 :=
  Masks.Cover.product (Masks.Product.column 343) hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x6ad3592c759cb241188720e, 0x6ad227d39188b9381248e24, 0x6ab2e8c3c9d8ab401441c08, 0x6ad1b82b3d506a2a9243810,
   0x6a11d6a2cd5c923c9004007, 0x6ad156d3517879381648e02, 0x6a91c82b9584b23c9548000, 0x6ad1b843b1c0b23c9542000]

def area5 : Nat := 0x120000000000000002000808110000441800a00000

theorem checked5 : Covered area5 :=
  Masks.Cover.product (Masks.Product.column 343) hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x6a93e8d39564ad391543000, 0x65f25642c8e470379544800, 0x6911e843c95671329648e00, 0x6ad367b3a59eb2411c8aa00,
   0x68d1b7b3c95ca8471408000, 0xd4e8d1e843ad468e1d0e45c18, 0xd1a3cfd75ac95a743911c6024, 0xd4e66fd723855aa34711c5017]

def area6 : Nat := 0x14000000000000000000000010200000800000000000007e

theorem checked6 : Covered area6 :=
  Masks.Cover.product (Masks.Product.column 343) hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0xd3a26f2591d4e4652e8e40200, 0xcd63d08793297679270800400, 0xcda6b1b793116479311380200, 0xcce44e46a32912722a8e81000,
   0xd52851b6bac92c792e1544000, 0xcd65d228abc9c2b2391547a00, 0xcda32eb732cd3c8e398e46005, 0xd024b1d75b8566923911c8203]

def area7 : Nat := 0xf2280000000c8000000000001881006000022000000000000

theorem checked7 : Covered area7 :=
  Masks.Cover.product (Masks.Product.column 343) hubs7 (by decide +kernel)

end Seven.GateStar.Joint.F2320
