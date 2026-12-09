module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs023NSound
public import Draft.Core.GateRowsData.Hubs035FSound
public import Draft.Core.GateRowsData.Hubs111FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2154

def table : Masks.Tables := Masks.Tables.stored Hubs023N.chart Hubs035F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨7,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2fd76285042c, 0x3456628c5c29, 0x3256bb196065, 0x33e8a9803010,
   0x15da086230, 0x3254da206020, 0x1a72089230, 0x1a33d48808,
   0x2ff76285042e, 0x2cb5da488209, 0x32586bb9766a, 0x33e92b4d3020]

def area0 : Nat := 0x200000003cd80004300080006e7cd77be07f80200005a01e0200358bdfdfcc47c3eede9e5

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3426628c9227, 0x325761a89228, 0x32557a18ca10, 0x34e509946e20,
   0x2f6612085a17, 0x3429c489ae08, 0x3467ab10c210, 0x33e903517627,
   0x33e92a8cb016, 0x34692aecf02c, 0x33e6a30d7654, 0x3467e3a12449]

def area1 : Nat := 0x2b06000000000000000000001010000000078d1e7008b5e4000000000000021f9c820035d7af59511a52fa

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x4c461208d0200c, 0x3467ab51768a, 0x33e62248a230, 0x314499843010,
   0x3409f24d1a1e, 0x33e942284011, 0x33e762087e12, 0x325661f8921d,
   0x2f06e24d0428, 0x30662a4d2420, 0x337661786e20, 0x2fd762852448]

def area2 : Nat := 0x500022000028280411040000000000003ef792bb2f3a050938c210000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x3427628d2049, 0x660f5509046e30, 0x5eaf06ba284820]

def area3 : Nat := 0x40000009000020000004800000000000000000004c00000a40000002400

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,3⟩ ⟨0,3,5⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,3⟩ ⟨0,3,5⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2154

namespace Seven.GateStar.Bank

theorem r023035111 : AllLabels ⟨0,2,3⟩ ⟨0,3,5⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs023N.fits Hubs035F.fits Hubs111F.fits Hubs023N.sound Hubs035F.sound Hubs111F.sound false 1 Joint.F2154.selected Joint.F2154.complete

end Seven.GateStar.Bank
