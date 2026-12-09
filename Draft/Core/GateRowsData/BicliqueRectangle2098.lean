module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs544FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2098

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs303F.chart Hubs544F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x652d03d95c3c1c, 0x59e9844a10900f, 0xc51d0c23e908260f, 0x660e85a1f4f20f,
   0xd31e6a0421203e1e, 0xbf1f6d1449203a1c, 0xd0a42d75e1dc3a09, 0x63edb5a1f4ae0b,
   0x642ed592bc9012, 0x6790881ba11e09, 0xd09deed24090240f, 0xcb612ef4497cae0b]

def area0 : Nat := 0x25afdeed1ef560c69a17e0783

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x652fc769e03812, 0x660f35b1f4be0f, 0x6770979a18ae1e, 0x6611058a40aa0e,
   0xcf202f25e15c1809, 0xc89d0d75d1dcbe1d, 0xcee16ed57a342407]

def area1 : Nat := 0x4000005000035121018c078

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨3,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨3,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2098

namespace Seven.GateStar.Bank

theorem r015303544 : AllLabels ⟨0,1,5⟩ ⟨3,0,3⟩ ⟨5,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs303F.fits Hubs544F.fits Hubs015N.sound Hubs303F.sound Hubs544F.sound false 2 Joint.F2098.selected Joint.F2098.complete

end Seven.GateStar.Bank
