module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs011FSound
public import Draft.Core.GateRowsData.Hubs421FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F906

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs011F.chart Hubs421F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd4e10e56ea750e3d, 0xcea3cdd591ccb83b, 0xcd1c69d4399cb82a, 0xcea22ec701244e00,
   0x59e93491105216, 0xd3e72c8549909c2c, 0xd31cad6500f45c2c, 0xc09c8a24f21c9e2a,
   0xd0a66e05421cec5c, 0x5bea6439405a02, 0xd3df0da64a045802, 0xcda4ae4369906424]

def area0 : Nat := 0x46a80000ce000ad0040081a6c000000000044ac0009a6400296d3ada025fd6f84929ffff380000002008ade0000325fffe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xc3da2992e8d04e04, 0xd3184ad3b1ac2c08, 0xc3dc8a23b0ec4e1b, 0x604e46b9c8a004,
   0x66b136ea451060, 0x64b0f72224680f, 0x5d0ac49a489e06, 0xcf9909b3913c642e,
   0xd41d89d3c1405815, 0xc95c8ad440bc2008, 0xc521ec2358c84e17, 0x6ad4a8a308da17]

def area1 : Nat := 0x80139580839746181ad7e31e08021810110003a43041129120095000000090464080202440000000000300c0004c25011

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x606b2379807227, 0x63cd5609ac6816, 0xc71acc0501906416, 0xd3e00e5390ec5826,
   0xd4dfec9278c85e27, 0xd31a699409b8c82c, 0xd3de4c23a1807616, 0xd29beac511d87a2c,
   0xd46890c729ccc027, 0x5ead1401245a27, 0x64cec40900581a, 0x68ad7391bc7202]

def area2 : Nat := 0x6300020020a48908c3421028800000024a13b4000040071cc400000038c821049400847980000484400002104204101084

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5f66d220a82c00, 0x5b4c05d9a0721e, 0x6991d8634d402e, 0x66acf4c1f09e15,
   0x66302511405402, 0x68adf509708802, 0x6a710649389027, 0x66a983f1bca82c,
   0xcad8089341102c01, 0xd4e991072b585810, 0xd2a3ad661280642c, 0xc95acb1449386801]

def area3 : Nat := 0xe84c8003480b3a341c12044140000001905c024210308c8029000000000000008017448000000493000058000008000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xd2980682209c1004, 0xcfa56e864a085c2c, 0xc6a00e660a207616, 0xcea22f02489c4601]

def area4 : Nat := 0x40104200000000010000000000000000000401040101004200000000020000000000000200000000000000000000280000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F906

namespace Seven.GateStar.Bank

theorem r004011421 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨4,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs011F.fits Hubs421F.fits Hubs004N.sound Hubs011F.sound Hubs421F.sound true 1 Joint.F906.selected Joint.F906.complete

end Seven.GateStar.Bank
