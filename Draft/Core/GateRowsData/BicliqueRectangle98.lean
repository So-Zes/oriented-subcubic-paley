module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs041FSound
public import Draft.Core.GateRowsData.Hubs244FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F98

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs041F.chart Hubs244F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x68cfd491c86c10, 0x60af45dacd1403, 0x62aec490e04010, 0x64cd764a489220,
   0x63293411248218, 0x66ce44da0cf461, 0x6a72c7a2ccdc10, 0x68cf455a289208,
   0xcba0af674b215853, 0x2ec619a89210, 0x67d027d3b09410, 0x6a8c4519242008]

def area0 : Nat := 0x48048f020008a10001a2120c5a916ab18b168c48396880ae042840912484091000401020068b926e08a102c48bd24cf29

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x64c822c8542002, 0xd2e4acf531241001, 0x6892b8ea486808, 0x66d157a3391439,
   0x64cff762484017, 0x60adf652cc9208, 0x5d893379a09210, 0x6acfd2c8c42c10,
   0x6acc9512649220, 0x6550e762489210, 0x5fadc411248205, 0x6891d7a254c408]

def area1 : Nat := 0x22689008260501862cc09800718a12661092228c0b926499a10844200400000000008200004000400100128c4a204004a2

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x69d016a2592420, 0x598a33d16cae00, 0x664d459a48722d, 0x62aec4c9c87218,
   0xcb9d2c8491646410, 0xcf24b1d6a228f23c, 0x30d76248a208, 0x68cca519247208,
   0x684cc451047230, 0x67d2560a78b210, 0x68cfd451045415, 0x5eaec539240e04]

def area2 : Nat := 0x308c02016c0008000000004207b42d2050c208acae0200c6a0080320802e08a421000086263af822348ec2aa4a98225128

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x60aad4b1e8a608, 0x69d246e2812420, 0x600f8762acd010, 0x58895411641c08,
   0x600ec491908c10, 0x674bb49180a008, 0x64adf6ba749220, 0x6590d76290a208,
   0x690fa619a89210, 0x67b0f5999cc208, 0x69d256ab455620, 0x618c759a48b208]

def area3 : Nat := 0x48200004a0c000000000000001020a0808200201004a0c08042148920000104c42c000b00c496824b515060ec935216500

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xc9590a3439248a08, 0xd19babb4920c6410, 0xd1e54ff451246001, 0xd1a0a953d1648a24]

def area4 : Nat := 0x100000000000000010000000008000000001080000400c00420800001280080000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F98

namespace Seven.GateStar.Bank

theorem r001041244 : AllLabels ⟨0,0,1⟩ ⟨0,4,1⟩ ⟨2,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs041F.fits Hubs244F.fits Hubs001N.sound Hubs041F.sound Hubs244F.sound true 2 Joint.F98.selected Joint.F98.complete

end Seven.GateStar.Bank
