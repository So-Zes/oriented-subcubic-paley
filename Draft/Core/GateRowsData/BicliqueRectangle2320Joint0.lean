module

public import Draft.Core.GateRowsData.BicliqueRectangle2320Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2320

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6acfa74b81646b208e42205, 0xc8a2af475ac93c83390e44806, 0xd4e67257d3ad64451c8901c04, 0x6a72c82b91b4ab469644404,
   0xd3a3d08793858880228e40800, 0xd5a390f67af164ab419c4aa10, 0xd5a37077132164792c8881c00, 0xd1a37197b3c9aeb2391747200]

def area0 : Nat := 0x96036b9f803580000000000000000000059d2000000000069

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd5a48fa712e4e655270a82e15, 0x68508792ecf4712e9544000, 0x6ab3392bf5d8ab401c8b81c, 0x6ad1b843919ebb51a1c9207,
   0x68d3e8eb7564ae49100720e, 0x6a54e7d399a8b2490f01c00, 0xd5a48fa6b2ad528231100481c, 0x1ab4f9f4d4642c95a7939994b200]

def area1 : Nat := 0xb0000000000000006805a0342e000006801a3400

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x691338ec61c6b3471147800, 0x6ad1e7e38972793a124801c, 0x6831d793855aa1492007807, 0x6a742923b19eab38954740e,
   0x6a525722b9127a2a8380400, 0x66b08722b91c832c9546000, 0x6ad3e89bb164833b1c8aa00, 0x6671b7a3c96071359448200]

def area2 : Nat := 0x24000006800000000000000044241400000260804200000

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 343) hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6a53e83bc9c6ae4a9d8aa00, 0x6a91d7a2c15675350f8380e, 0x6ad2f8cb8da8ab3a9643807, 0x6ad1d83b8d547a288f81c07,
   0xd225508792e524823d1408e00, 0xcce44f5762cce4612c8c43804, 0xc21e4e0552391255270880800, 0xd1a4aeb652c15a723891c5003]

def area3 : Nat := 0x104000000000000000210121a000c00005000c880

theorem checked3 : Covered area3 :=
  Masks.Cover.product (Masks.Product.column 343) hubs3 (by decide +kernel)

end Seven.GateStar.Joint.F2320
