module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs253FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F284

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs131F.chart Hubs253F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3398d2b0d45c, 0x344621d07a2a, 0x34d86b958002, 0x31872a486a10,
   0x31a7a2cce61a, 0x68cf46e1d8580c, 0x6350f72a350e04, 0x351829e87a29,
   0x29b4a9d0b618, 0x346732749201, 0x34e87afcec01, 0x66ce6642a0d631]

def area0 : Nat := 0x98acd28fd287299aabfef85aa5aa7da4c209e2c104100e00a36af5d9ba6fefb5b4cbdeff6e4cb1081ed15464944be2f589

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x67518540f87430, 0x30572ab47604, 0x3477f984b202, 0x3506629d0402,
   0x2e5601287202, 0x68d1862290d647, 0x3477e984a802, 0x34f87a48a202,
   0x674ad321841a01, 0x62ae165254e659, 0x3268ab94ec2a, 0x2ff53a28f404]

def area1 : Nat := 0xbe2192b64867bbaca6b2b56ed0010482d9b802171b0ea85a1832924a24006592c0010982291400f2229aa22b0c30000000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x35081bb13604, 0x35180ab10602, 0x353762ccc804, 0x5b2a71d0844015,
   0x645055d8ec1804, 0x3167628ce604, 0x32e8f374b804, 0x32a80ab4ec37,
   0x34f859d89401]

def area2 : Nat := 0x20018c466190c200009022219840620800000000862018000a00134c26aaf4b2da05083381240a00cf4104a350d2008003

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F284

namespace Seven.GateStar.Bank

theorem r001131253 : AllLabels ⟨0,0,1⟩ ⟨1,3,1⟩ ⟨2,5,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs131F.fits Hubs253F.fits Hubs001N.sound Hubs131F.sound Hubs253F.sound true 2 Joint.F284.selected Joint.F284.complete

end Seven.GateStar.Bank
