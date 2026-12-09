module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs121FSound
public import Draft.Core.GateRowsData.Hubs311FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1815

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs311F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xbedd8e868a443c0b, 0xc8606ba481f4f41f, 0xd4662f37422c7c1e, 0xca52490409303c0f,
   0x68ae74c24c900d, 0x6630479b69627d, 0xca5e6e8409f4883a, 0x67b035e241143e,
   0xc6a08de3a95c900b, 0xba18276240f45c1f, 0x65b2590ba95e13, 0x65326812408c13]

def area0 : Nat := 0x7ce47b896e7bab5696e8b9004d92fe9e082fe246994484000772f5929e6c69bfdaf58b960f641c426641f62d509fe8adbb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xcd1d8993a9201608, 0x698f0489a07e20, 0xd49eac3440fc580d, 0x65b035dae8981f,
   0x5ecd1622a4b01e, 0x66303489203e1e, 0x67b0279ae8f00f, 0xd3a38df499f84e13,
   0xcf63cba3d0e0260a, 0xba93049241101e0b, 0xb8d62ac481f4bc0f, 0xc39e2d1531f8b050]

def area1 : Nat := 0xb969b4e7019d68fb695e1c63bfcf0002f4b9a485205211c02a018428fca438e633a282c920586fa8c08a0000000e08438e

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xc79e6c354a40901e, 0xc31e6ba4495c780d, 0xc61f6f174aa13e81, 0xd2d9ac2389303e0c,
   0x657116f9f8b00f, 0x693046fabc260b, 0x65b23699f0b257, 0x6511853a40981f,
   0x6a8fb4c1f8900f, 0xcf1e8f3742e95e0d, 0xd4606f0589f4ec58, 0xd321ce8488fc260d]

def area2 : Nat := 0xc21980b7a30a08920a093403780c80200000000803e83b38dc31a5af743320c04938878487d0c00033440003f8f2aa338e

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,1,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,1,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1815

namespace Seven.GateStar.Bank

theorem r013311121 : AllLabels ⟨0,1,3⟩ ⟨3,1,1⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs311F.fits Hubs121F.fits Hubs013N.sound Hubs311F.sound Hubs121F.sound true 2 Joint.F1815.selected Joint.F1815.complete

end Seven.GateStar.Bank
