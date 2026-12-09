module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs114NSound
public import Draft.Core.GateRowsData.Hubs154FSound
public import Draft.Core.GateRowsData.Hubs333FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2909

def table : Masks.Tables := Masks.Tables.stored Hubs114N.chart Hubs333F.chart Hubs154F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd221eb955a38ea3e, 0x6830875b89288e, 0x6751675a38640e, 0xd3e3afa78a8cd45a,
   0x66719833756431, 0xca20c9b321843800, 0x664eb6e274b80e, 0xd227efd793817070,
   0xd4a5116793897240, 0x61ef14b1d4b407, 0xd3e2cfa78a98fe47, 0xc75e479289005007]

def area0 : Nat := 0xbfa2afa66d1f6ee19bf7afffc210401ab6af17c00013fe56b3bf8bfabae5fff3b5969f2bb42100000844a3fc000bbf5dff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x69f246b2750055, 0x67506439848e1c, 0x602f26a2590e5a, 0x6670f4b238fe40,
   0x69cd44e91c3804, 0x658e3601f0b40e, 0x5f4f15ca30f240, 0x66728843c92855,
   0x590b94da389c21, 0x67f067d3c93a55, 0xd3e491d71a908e3e, 0xd219ec45c2511c43]

def area1 : Nat := 0x2ff39fa46339ad7d3ebdbeffa00500008e406c0090edb18fc3ffeffe8e6eecee2d7fef6e6800020828a556940002088ade

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6ab0173a510040, 0x690f967ab91840, 0x667246eae55c1c, 0x682f273a59005a,
   0x640fa67ae5181c, 0x6a9054ea1c8e21, 0x6a5066b2748e1c, 0xcb202f14b1c4aa38,
   0xcfe41017028caa38]

def area2 : Nat := 0xa6225a04d2b7c9c9125e0ff4000c060860186325a0482210b1c621cc464240a00224194040000000240298410c4426451

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,1,4⟩ ⟨3,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨1,1,4⟩ ⟨3,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2909

namespace Seven.GateStar.Bank

theorem r114333154 : AllLabels ⟨1,1,4⟩ ⟨3,3,3⟩ ⟨1,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs114N.fits Hubs333F.fits Hubs154F.fits Hubs114N.sound Hubs333F.sound Hubs154F.sound false 1 Joint.F2909.selected Joint.F2909.complete

end Seven.GateStar.Bank
