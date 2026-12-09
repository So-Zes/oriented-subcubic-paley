module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs502FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F374

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs502F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3487fb94d646, 0x33a78b20dc32, 0x33e903750e29, 0x34880b20c62a,
   0x3167321c722d, 0x32e8b3754864, 0x3167335cc818, 0x3016b1d8d231,
   0x34864250d615, 0x33a761ac6a15, 0x6750f722f8e672, 0x3518b300c810]

def area0 : Nat := 0xcb9f6dab8efffecd97bffd094000a8e8000effc000d9df6faffed32a775d7ff56dfdfffffc000304c4103ffc000ffff4fd

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x654f4542904618, 0x33a6a9f06404, 0x3326ea750e5c, 0x33a8eb64d63b,
   0x691016b26c540e, 0x65101521885428, 0x65e92270c44601, 0x347652910a4e,
   0x31678990a601, 0x3166a990b432, 0x33a833750e5c, 0x348809e46a2a]

def area1 : Nat := 0xf73cdf6286abff49916dfbfec0000525e77593d09c37ae94dfdecb68ff7fb7dde7f7d70003757e67c000df7c0000002f6b

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F374

namespace Seven.GateStar.Bank

theorem r001140502 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨5,0,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs502F.fits Hubs001N.sound Hubs140F.sound Hubs502F.sound true 0 Joint.F374.selected Joint.F374.complete

end Seven.GateStar.Bank
