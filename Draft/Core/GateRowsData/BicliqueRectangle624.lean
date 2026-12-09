module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs040FSound
public import Draft.Core.GateRowsData.Hubs214FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F624

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs040F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd19eec955210e22e, 0x6890263a98782d, 0x6ad02692aca427, 0xd0a04d23c91c4e1c,
   0x622e469aa4be06, 0x6891c531c8d03e, 0x592aa430f05c10, 0x604ab532186820,
   0x6ab117226c6e16, 0x62ed7591b46825, 0x666d34f9a0a019, 0xbc90c6f1c8d02805]

def area0 : Nat := 0x67dc00053f3d7d

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5f8db580d84e1d, 0x6a4fa571345227, 0x68b00531887c2c, 0x68afa4d1d4841b,
   0x632e23417c2e08, 0x6ad456da98d008, 0x667114b1d4be1b, 0x622c9551005827,
   0x626c952a2caa16, 0xbf9a6ae4313c7212, 0xc5dbcd24b0d45827, 0xd1da497470f84e00]

def area1 : Nat := 0x2100a000009868000ccfc292

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xcddf4d9369985829]

def area2 : Nat := 0x2080000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,4,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,4,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F624

namespace Seven.GateStar.Bank

theorem r002040214 : AllLabels ⟨0,0,2⟩ ⟨0,4,0⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs040F.fits Hubs214F.fits Hubs002N.sound Hubs040F.sound Hubs214F.sound false 2 Joint.F624.selected Joint.F624.complete

end Seven.GateStar.Bank
