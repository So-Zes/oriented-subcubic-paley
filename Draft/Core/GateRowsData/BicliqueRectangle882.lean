module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs150FSound
public import Draft.Core.GateRowsData.Hubs440FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F882

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs440F.chart Hubs150F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a43ede404, 0x180be87423, 0x1809546402, 0x1a8321201c,
   0x1521e4c804, 0x17db3d0e3c, 0x180b750004, 0x179b613a55,
   0x1964582409, 0x1a44cce419, 0x18b421cc87, 0x180ab4961c]

def area0 : Nat := 0xfcff90fb8efe7f080334f0000000f9fd254cc7fb4fb8efd3fc43ffdf2218248000310f00016550000248d4bf9df229b75fb2ec000b8aec2b8a68000000229ab9af2da0a40090b0aeebbb8ed75df8effffc81f7ffbeff657fffffff9cff7feb8eff7b02c000000000008a68000000229a00032da0240090000229bbaef7dfbabff7fca7f36cb8ef6dffdbffff9eff3febabfffbffff9cff2fff77e99f12f2123007f6fff5fe5bfbffbbfff7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x18b3c8fa6c, 0x19d2583a09, 0x1a89ac802a, 0x181a58e615,
   0x1ab474f202, 0x180a911e80, 0xd5a1064, 0xc7590b2,
   0x167ab0b80f, 0x1a43b4380e, 0x19d1e4ae52, 0xb750e40]

def area1 : Nat := 0xb0ef9cf00001246de4000b7bf94d049153d24a694d96ed44120e7ddf739c524f1e4411a73fd6f14950193066d5de77d4f4435a5b52da00c00003dff4352a6263910c4f7ff5ff20015f720e79cf6fb957561e4968e73fb6d2591459242794fe77d4f120e7df700000c061e45b40001844000101936f45b402415f5435a5b520800c00003dff435282263910c4f7ff5ff00015f7908c5b63da56df9ca4f797dbaffb39a57fe16f5ffeb589415

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x199a1c8a2a, 0x1582b09c07, 0x1793893a42, 0x199b796432,
   0x1963995e2a, 0x1a44b1c22a, 0x18b340f220, 0x18b278f20b,
   0x19d3e8541e, 0xb58721c, 0x14b1507a23, 0x17d3605423]

def area2 : Nat := 0xdb2c258f18c000aae80000000a00f18e29a29a0248c20f6590001ef7210b673dfec1000001ffb0413efb00008c4210b673bdbd679b08df7b7dc41400001f79b5bd67129a0248248b77deffd6f74107f7bdfef3df00017fb65bf6fbcb6e2beeeaf7ffbdbd679b08df7b7de41480001f79f5bd6712da0248248b77dbdbce78f5bcd2f7de41480001f71f5bde712da0a48659a73d8a692d40000000535b29e89716c501010d6ca6e2de887b2de

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1a433d484a, 0x17d2743a12, 0x18ea910033, 0x199be8ac19,
   0x17d3910e09, 0x1842c91639, 0x2a637990ac32]

def area3 : Nat := 0xc01800040144254105451149144151d45245164000c03b40700010040000000425000002490040001094024000002490848008000000000000000001490000011052400200000002002800800000004250000410000040110d00000000000802840100010040000000425000002490040001094024000002490848009004887a427425441016d940511d15b40260000827bca74032008c87e0034105441935d04140144935146049e03b827

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨4,4,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨4,4,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F882

namespace Seven.GateStar.Bank

theorem r002440150 : AllLabels ⟨0,0,2⟩ ⟨4,4,0⟩ ⟨1,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs440F.fits Hubs150F.fits Hubs002N.sound Hubs440F.sound Hubs150F.sound false 2 Joint.F882.selected Joint.F882.complete

end Seven.GateStar.Bank
