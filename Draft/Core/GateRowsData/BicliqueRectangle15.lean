module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs014FSound
public import Draft.Core.GateRowsData.Hubs244FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F15

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs014F.chart Hubs244F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5faec7228cca20, 0x68cfd491c86c10, 0x68cca519247208, 0x622f4411a48205,
   0xc39d8aa490c82004, 0x62aec490c84010, 0x66cab499bc9228, 0x64aec63aa91020,
   0x60cf46eacd1408, 0xcba0aec299447820, 0xd35866e248d82210, 0x67d194919cc010]

def area0 : Nat := 0x25809697fc9f616e51e517fe09b57bc96a16f400012ec000277c5ff823c29f12cd0c507fe4bb431c5bb12d418f32fc69a

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5d89b321244008, 0x5f8c65120cf035, 0x5f8dc411c88228, 0x6ad268ab5d2418,
   0x65d0c7a2ccce40, 0x68d057a2ecea65, 0x684cc451047230, 0x66cc8491242008,
   0x68cf455a289208, 0x66d157a2287208, 0x6a4ca5da489408, 0x65d0563b050059]

def area1 : Nat := 0xef040124b022abdbcd3bdbfe50f00090f530ce0cf0db009a108a00c108832a058241c0080000108849984304100000008

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x65f263d1646000, 0x5eae44d9e8c228, 0xd46672e92b88ea49, 0xcd9b2d7490e47020,
   0xbedd8e55f9cc9220, 0xd0a0092451248c30, 0x6a4fb5019c9220, 0x66505439e8c220,
   0x5d8c84da488c20, 0x5d8a33d1406e20, 0x68cf43799c9208, 0x67b0f5999cc208]

def area2 : Nat := 0x14547180000041000025111740000000000000077900004010254171042476b000088705e41791dac000000016004201b5

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x66cf4761884008, 0x6ad00762a4c410, 0x5a898491448008, 0x67cfd7230d1410,
   0xd4a6d0173a9c9220, 0xd3a4ae24f1241806, 0xd3a0cd1490d81001]

def area3 : Nat := 0x60000522000000015a400000004010000000000010406500820000000002814310040000000094020812900000c4

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,1,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F15

namespace Seven.GateStar.Bank

theorem r001014244 : AllLabels ⟨0,0,1⟩ ⟨0,1,4⟩ ⟨2,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs014F.fits Hubs244F.fits Hubs001N.sound Hubs014F.sound Hubs244F.sound true 2 Joint.F15.selected Joint.F15.complete

end Seven.GateStar.Bank
