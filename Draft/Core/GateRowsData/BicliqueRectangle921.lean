module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs041FSound
public import Draft.Core.GateRowsData.Hubs121FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F921

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs041F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31d792e4e439, 0x3568b390e407, 0x636ab391703815, 0x341722ace455,
   0x31d72274720e, 0x5bedd5921c802a, 0x35692390f239, 0x6711d722651c14,
   0x6ace2649c88e26, 0x6aceb649d47203, 0x31d591c86a00, 0x6ad08753187202]

def area0 : Nat := 0x6c80f085b07bcfc626eb3fda66cba3cf9297eeee615d2db6f7b1210a5847bcf0003ef2fdfa59aebd79f27dc2e745b7dff9

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x683246b2d4aa02, 0x31d6b2ad1c32, 0x60cf25c9ac6414, 0x674f54ea1c6a1c,
   0x667166321cb80e, 0x63acd4ca389c0a, 0xc758ec455a308029, 0x35675aacd639,
   0x63ab2391306a04, 0x6832482394aa0a, 0x62aeb53a388e21, 0x69f1075aacfe44]

def area1 : Nat := 0x5f86e3150876cdf2957c1ed97e6593a6608ebf6f91300c00000017b80002f97000158e406082ae63ed1b3c63cb9

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3568433c8000, 0x35667a88e400, 0x610dd43968380e, 0x6571275aac7221,
   0x648b9589e47614, 0x68331792e4ec21, 0x6ad1d669f08027, 0x674dd401707607,
   0x671245c9e49c24]

def area2 : Nat := 0x67100000000000c017101904c405c01700342144175040104420afa89e3130c000328a7ea6520c8253ad7aa2baab4b138e

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,4,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,4,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F921

namespace Seven.GateStar.Bank

theorem r004041121 : AllLabels ⟨0,0,4⟩ ⟨0,4,1⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs041F.fits Hubs121F.fits Hubs004N.sound Hubs041F.sound Hubs121F.sound true 1 Joint.F921.selected Joint.F921.complete

end Seven.GateStar.Bank
