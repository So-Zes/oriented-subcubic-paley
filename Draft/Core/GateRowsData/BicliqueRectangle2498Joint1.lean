module

public import Draft.Core.GateRowsData.BicliqueRectangle2498Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2498

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x19ebf9cece5f26d0643, 0x34e88b318ac12a0d0620c, 0x33295360de63238b04e09, 0x34da2451a8a6378c8581f,
   0x3458ac2db6ca36964580d, 0x343913b1b6c7459b4ce37, 0x34690419d8d45c1b05816, 0x34597419d2c3339484e12]

def area8 : Nat := 0x8020000251000008808a0803109000000004a80000802000000000000000000000020000000004210000000108c000

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x30b5ba98ca64278b04e1f, 0x348a3c81bab8361142c08, 0x34583409ae89309002c09, 0x3026d2d54c8a401405812,
   0x345993719ea6379744e1d, 0x34891c4da66d2c0d85812, 0x34b9bc5dcec94ba301007, 0x34e7cb5d6a6c2e8c82c10]

def area9 : Nat := 0x6100800000490000000000000000000000000000100000800000000000000000004100000000104000000000000000000

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

def hubs10 : List Nat :=
  [0x33286b612889321405820, 0x3288336990c3379484e08, 0x34563a992a6f319605824, 0x33291b6d64a5431609e40,
   0x33d833296e92369649e40]

def area10 : Nat := 0x4000000000000000003040000000001000000000040000000000000000000000000000000000000000000000000000

theorem checked10 : Covered area10 :=
  Masks.Cover.packed hubs10 (by decide +kernel)

end Seven.GateStar.Joint.F2498
