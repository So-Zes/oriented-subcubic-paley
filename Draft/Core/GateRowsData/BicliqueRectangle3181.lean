module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs144NSound
public import Draft.Core.GateRowsData.Hubs214FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3181

def table : Masks.Tables := Masks.Tables.stored Hubs144N.chart Hubs000F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x68d267eb511461, 0x6a9106a2850459, 0x69d1050984a008, 0x5faf56e28d1451,
   0x6850d61a28e259, 0x69cd761994a008, 0x685258e28cca3c, 0x69d1582b713661,
   0x698f270188c210, 0x698fc7a26d0041, 0xd526b167eb716692, 0xd19e8ae509e8b831]

def area0 : Nat := 0x802d2410001e790001f6f2bf5a6372dd4b9eefc0a4a9effff81ad2530001d7f0000f7e7ffae6ffdfdd76dffc97edfff77b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65cdc59a28a010, 0x6a53e7eb894236, 0x62aec61a249210, 0x60ad759a28c208,
   0x62aca54a8d1441, 0x66b1b8ab116630, 0x6a9198838d4259, 0x69d1365278ca5d,
   0xd0a30fd6a24ce259, 0xd4a1ae350a08b251, 0x66af571a8cf42e, 0x65d056e1bcc220]

def area1 : Nat := 0x832b0e400024bb00021b5d7fb2cbd6d45b913651a5c30f6ff104684d000289600027ff84dec4fa43e59d0822db7b0cecff

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x66b1588310b22e, 0x69913621bc2007, 0x5f8d461238f450, 0x6a8fc7a3b12c40,
   0x66b1b7ab8cc217, 0x6851c6d28d244a]

def area2 : Nat := 0x420000008112d0000c2b000044374b400184a192d5434120000000209702540001042457882009a000461080024548000

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,4,4⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨1,4,4⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F3181

namespace Seven.GateStar.Bank

theorem r144000214 : AllLabels ⟨1,4,4⟩ ⟨0,0,0⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs144N.fits Hubs000F.fits Hubs214F.fits Hubs144N.sound Hubs000F.sound Hubs214F.sound false 1 Joint.F3181.selected Joint.F3181.complete

end Seven.GateStar.Bank
