module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs130FSound
public import Draft.Core.GateRowsData.Hubs214FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F737

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs130F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5fcfa69210be16, 0xd0e3cdb368f4662f, 0x62ec75320cda55, 0xd4934682109c3602,
   0x592a54317c6417, 0x622a6328f0360b, 0x604db3813c6c27, 0x666c7531b49a2c,
   0xd55a6ac4313c6e06, 0xca204e5691484e1c, 0xd098ec63699c962c, 0x5b6c952a18702c]

def area0 : Nat := 0xffa00007ff3bc1

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6890864aa47c1d, 0x6a9378135c681d, 0x604e36c2849627, 0x66f027919c9e45,
   0x68ad36727cf237, 0x622c952a185806, 0x670fa552107027, 0x68afe79298d024,
   0x68b0264a94aa17, 0x68702531e4682e, 0x6891c531a05a1b, 0x6a91169aa8c837]

def area1 : Nat := 0x65e0008008d3f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xc5d8ea636958a446]

def area2 : Nat := 0x1004000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨1,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨1,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F737

namespace Seven.GateStar.Bank

theorem r002130214 : AllLabels ⟨0,0,2⟩ ⟨1,3,0⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs130F.fits Hubs214F.fits Hubs002N.sound Hubs130F.sound Hubs214F.sound false 2 Joint.F737.selected Joint.F737.complete

end Seven.GateStar.Bank
