module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs011FSound
public import Draft.Core.GateRowsData.Hubs241FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F896

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs011F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xca22ce1391505a00, 0xce9e2d95421ca20e, 0x6970664300dc4e, 0xd3e41071a8981408,
   0x6711c601906421, 0x674d94a1505a1a, 0x5c8ce419c8b404, 0x6a31266a4c8615,
   0xc61a89d429f0b807, 0xc358cad4718c5e14, 0xd4e1e9c260d46814, 0x62cd4462289429]

def area0 : Nat := 0xe9430850c0374759447e5f74c0000002e1355840007f440008ff1c50c006d620ca93be3fff0010421840eb4c0003fdbf7a

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd3e0ee5601381408, 0x6751273ab51404, 0xcca0cf25a9e47208, 0x6a6cd3e1442a07,
   0x69f156a9fc7404, 0x62cdd6318cb42d, 0xce23cc0489a0c621, 0xd3e1eeb581ac7814,
   0xc798cbe3710c0c02, 0xd3e0eeb713009c0a, 0x66ce1601b88602, 0x6711e672511887]

def area1 : Nat := 0x4030420a8a012c39a1a486d94a284904000abb0000c4177ad88031044011a441480640c40500419005200480140c414000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6acf157a510e1a, 0x664dd5aa350e5c, 0x59cb53e0d40401, 0x6a2cd5a9d06a15,
   0xd4e9f22632b05e21, 0xc3d70b03186c2810, 0xcbe1ed6601c48e21, 0xd4e9f2472ae0c60a,
   0xb9dba732e168381a, 0xd2e44953710c5e0b, 0xcea39084a20cb823, 0x6650f6b2f8c853]

def area2 : Nat := 0x994f90b652c8900e63c5b0000208e124000114ae13200c8c0862120040005991492ca5000000054240001210000401318d

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6a50f642706414, 0x5a8ad3f968461c, 0x67f1a6db00c614, 0x69f20632b0be21,
   0x64d126a2148629, 0xd3e1eb0358ec2810, 0xcbe1ed6601d84220]

def area3 : Nat := 0x404400280262083084000a220090020aea90000108a0a40920020308642000008200000001b08000000000200000020000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F896

namespace Seven.GateStar.Bank

theorem r004011241 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs011F.fits Hubs241F.fits Hubs004N.sound Hubs011F.sound Hubs241F.sound true 1 Joint.F896.selected Joint.F896.complete

end Seven.GateStar.Bank
