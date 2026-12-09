module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs041FSound
public import Draft.Core.GateRowsData.Hubs511FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F111

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs041F.chart Hubs511F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x68cfd6728d0661, 0x68d194b1e8c228, 0x68cf4559c85010, 0x6acfd411646000,
   0x34e7eb512451, 0x62300762c8c410, 0x68cf4522286018, 0xcfa48d463b0d6667,
   0x6832a7eb516a8a, 0x6ad1d6728cec51, 0x66cdc6226c922a, 0x659156926cc659]

def area0 : Nat := 0xc43a590000018e7616787b00c706fe3f78fb22e5bb753c39ef426d0300012091406787fe2e382fe3f68b520e50b342eb0b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x62aec4da28c415, 0x63aa33d0e46008, 0x5fad43c9646006, 0x5ece455a28c218,
   0x68ce44a9a8c228, 0x63ae44a9a87a18, 0xd19ece651a286002, 0xc99b282308a02a05,
   0x66d157a258d235, 0x6a8fa6e28cb230, 0x5faee411043008, 0x654d4559cc7230]

def area1 : Nat := 0x5210002364ec23522da0906c2d8b18859a3641ac3a77d2fa722001803eede817d25a090042fabc825909f7240980a62f09

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x668fd782088230, 0xb1d86aa3c984a228, 0x65d1d59a28e461, 0x65f2c8ab711414,
   0x60efa6e26cc221, 0x6aafd619e4a210, 0x68cdc50228c845, 0x600a3311846028,
   0x654d45e1f0c208, 0xd19e8d74b0a0200d]

def area2 : Nat := 0xba0f98df42900800000000822803c828009583480b080498eb00d0090002b0a920c000c82748b820a1081207d0b5004a81

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F111

namespace Seven.GateStar.Bank

theorem r001041511 : AllLabels ⟨0,0,1⟩ ⟨0,4,1⟩ ⟨5,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs041F.fits Hubs511F.fits Hubs001N.sound Hubs041F.sound Hubs511F.sound true 2 Joint.F111.selected Joint.F111.complete

end Seven.GateStar.Bank
