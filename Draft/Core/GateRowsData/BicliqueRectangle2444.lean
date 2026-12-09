module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs223FSound
public import Draft.Core.GateRowsData.Hubs434FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2444

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs434F.chart Hubs223F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3376d250da5e, 0x3437e3248c2b, 0x3347fa551825, 0x33f6c2e0ca1a,
   0x3288bb4d145d, 0x694cd529a0c641, 0x34273a94d018, 0x622cd5e9a02a07,
   0x665205a8d85027, 0x32889351162c, 0x61cd7358cc5027, 0x3378bb35827f]

def area0 : Nat := 0x229910c5dff108418eab788ca16d794d9eb99cfbbfc8d950052510002c23a00bf5b525c010d149611573f4dcf65ff7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2f96f27d124f, 0x5fcde3f8d06028, 0x68b066627d162b, 0x67b206bad44e08,
   0x2f665a0cd846, 0x665065c1943016, 0x66f1769b18cc5d, 0x342809a0a82b,
   0x2fc64a90ee25, 0x2f96f2709e27, 0x3498bafcf811, 0x32a739f8a445]

def area1 : Nat := 0x158000080250040002c7b56d304837d0df4b3e65bf5581120a08c00011046dd000292db9c880217360d6a4a4c1500aaf67

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2ff669988c24, 0x3376d1b4662c, 0x6870277b206a27, 0x686fe64a94f808,
   0x348772846819, 0x33785af4b40c, 0x2d867255183f, 0x33f90328a42d,
   0x3205c1b06c29, 0x337953a4f822, 0x2c54fa249e16, 0x67f06652d4602c]

def area2 : Nat := 0x12d64aa22ca28b4b5504100032df53cb0db92e04200a0a6afc10d11d288d124402409044310096ad410008480984915399

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x665146b2f05216, 0x67117672508e32, 0x6670658128582b]

def area3 : Nat := 0x49642280a4c2000aa821149e020808440000000000000000000000000000000000000000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2444

namespace Seven.GateStar.Bank

theorem r034434223 : AllLabels ⟨0,3,4⟩ ⟨4,3,4⟩ ⟨2,2,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs434F.fits Hubs223F.fits Hubs034N.sound Hubs434F.sound Hubs223F.sound true 0 Joint.F2444.selected Joint.F2444.complete

end Seven.GateStar.Bank
