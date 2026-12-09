module

public import Draft.Core.GateRowsData.BicliqueRectangle2855Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2855

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6ab1e78b5956803e0e46028, 0x67f1d72b91a8c3359004015, 0x6ad016b2acfe702d0a84208, 0x6691d7a3713a72288e85414,
   0xd3e48f476389489a39138800a, 0xd066d207335980801e0e45823, 0xcd2310c72b00fe751c8e04e18, 0x68b017639958a439168540a]

def area0 : Nat := 0x40010300093a00000000000d0000002042000132144896e350002200000800522250814a04000818000a28

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x69d166a30d3482368e42a0e, 0x6a51e7237d3a7f391b4802a, 0x6a3488ebd1c874359047215, 0x68d3e92bad3a72270f44216,
   0xd427d0f78b993a723593c7027, 0xd56350178b358076270e44215, 0xd5a2ce36fae558742c8e42a14, 0xd4230d65da74fe72300a82c0a]

def area1 : Nat := 0x1a002800800a4d00000020000100403d490023c080060800081001a009022600248004a15003

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6a34881391487c248f44614, 0x6911a6b3015082380e4540a, 0x67f25923b1acab400e44010, 0x6ace4662b1487a391387423,
   0x6953e8439180803b1ac8e30, 0xd16752572b0558881c89c2a0e, 0xcea4111722e1467a308e45823, 0xcea4b18723598070369687a16]

def area2 : Nat := 0x4801a00280003480d002100004001001840003003400080007c00000460003100e6024800068000

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 343) hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xd46190172299184f1d88c3007, 0xd3e2cf156a6cfe76208e43815, 0xd3e491a6facce4601c8a03008, 0xcce4b0f78b9d709d391c49c30,
   0xcd22cdf6b2e1246d270e4702a, 0xd2a04e55c2b10472369805415, 0x69d206b2ad00511d8e45408, 0x69d3486b4d989d39144541c]

def area3 : Nat := 0x61000040001a360000a0000d0400202000000b00202c00034b400100000000100064000010c004f2200000

theorem checked3 : Covered area3 :=
  Masks.Cover.product (Masks.Product.column 343) hubs3 (by decide +kernel)

end Seven.GateStar.Joint.F2855
