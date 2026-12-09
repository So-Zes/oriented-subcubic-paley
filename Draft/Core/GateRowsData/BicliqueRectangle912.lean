module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs011FSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F912

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs011F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6ab13741886a05, 0xce62ae2519a04801, 0xd59f8d2389405a27, 0xd1238df542851451,
   0xd31faa35014c5c02, 0xc41c8a23a94c6824, 0x6ab0851188a00d, 0x6670450a40a02d,
   0x5f8d7409005805, 0xd323aa33c8f85c21, 0x66324892e4ea5d, 0x6991469a810c2e]

def area0 : Nat := 0x9005a463493c231400b4cc63c5040000000fd04000d63582222101e4230279645001346738000025000077d03482f22fae

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66713499d4b053, 0xd11c6c2371a07217, 0xc6dd8a1319405800, 0x636c44f18c9003,
   0x684d7549846a27, 0x6a5026ba790205, 0xbad32711e05c0a01, 0xd1a20f2559d4480a,
   0xd5652df1f89c3e04, 0xcfa24e464aa9125d, 0x662fc6bac8901a, 0x66afc6ba710227]

def area1 : Nat := 0x9010240290049c0942210da740008840088000221029004042109085b1080301041fe9dfd80402104a605d24b60f258840

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6a8cf632c8de3f, 0x68afc6ba28980b, 0x67314611b4be17, 0x673106da809e24,
   0x66adf409804e02, 0xd3200d5649c87c2e, 0xd4a30fc6a2891061, 0xc21c0aa542789805,
   0xd59fae3611542e14, 0xbe1a6c158ab0903e, 0xcda387d1e8d05c04, 0xd1998c2398f02e03]

def area2 : Nat := 0x846b250ac8856069093ea334c0001d83882600800000023580001110820bd0a8208502204c000100808082080000005d32

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xd31fae6389045c06, 0xc55e6a23417c4805, 0x66ac6572406206, 0x684cf379102c06,
   0x66cfd611a09e24, 0x5faba3a8f06817, 0x66b1c68a98a003, 0x608eb611a07817,
   0x68af572a789013, 0x642df58a886824, 0x66d10711c4682e, 0x5fae46aae8c017]

def area3 : Nat := 0x84a000130c061928824198080000a083601a6f000010c0001002010000000418826008a8a2005c030b28000400024a0000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xd322ac9411045c1e, 0xcce10b143140940d, 0xd19faeb441807617]

def area4 : Nat := 0x8000080000000000000c0000000000000000100080800000000000000000000000000000000000000000000000101

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F912

namespace Seven.GateStar.Bank

theorem r004011514 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs011F.fits Hubs514F.fits Hubs004N.sound Hubs011F.sound Hubs514F.sound true 1 Joint.F912.selected Joint.F912.complete

end Seven.GateStar.Bank
