module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs135FSound
public import Draft.Core.GateRowsData.Hubs203FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1280

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs203F.chart Hubs135F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a1224f217, 0x1aad31be9e, 0x1a1465126f, 0x19ac6e2060,
   0x1a6c2dbea1, 0x1a23f1c088, 0x19ac444c06, 0x1a61a47c2c,
   0x1a6bf17e88, 0x17e3c9b42e, 0x1a2368ea6f, 0x18834d0c4f]

def area0 : Nat := 0x3e7d9bb5efc79b3e75d9f7e5e74fff7ffaf3f7efd7ff7dd1f166cd3b36ad4831c7cd9f1e7e7dbbdfef2b137edd6ff7dd139f3efdfbc38f8b062c48156ac59b34ecdab533e75fbf7c79f347d9bb7efc7830afc8bf5e5cf9f7eedfbf3e2cf9f767d79f9f177cfdfbe3dfabfefff7e5cf9f36ecdbb5f6eadd3776ed79f6efffbead5dfb77ffdf764efd7bf7efdbae6cd9b7225dab9f7edbbb7ae7cfbf7efdd1e74d1f66edfbf1e0c2bf22fd797

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x189b1cd024, 0x1a6bf1c4ca, 0x1aac08a023, 0x19ac4df436,
   0x1a93094224, 0x189a792c65, 0x1a11bc481c, 0x169a24ba26,
   0x185a847836, 0x1a2bf1aeae, 0x1a21d4de24, 0x189b095c88]

def area1 : Nat := 0xbd7fdb8a9a8fcb1b3edcc147c58d1e7c68b3f2c0dbbf66dd786069d1a34e9df9b7efccb77efdff6faeca3f0c69db2128df9604c5f136ebff7fefd5bf66efdffee6a6a3f526d9193201d160458f1a2c3cb1b7edddb77db3e74f0f12342cdfb7f57d9f0634d8f1a0cfb77b6dfdfa67c5e9b662cf3b6fbe1a587995a1469d3820a8d08d0204084120468102042090fdffb7f5fd9f6cf9d382448d003ce9e1c046818d363c6833e2cdd33147d9b

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x188421ae2e, 0x18a3294c88, 0x186304e624]

def area2 : Nat := 0x10e1c0870e001870e0438700080000000000000000000000000000000000000000000000004387021c380040000000000000000000000000000000000004387021c38004000000000001023008d3870481180469c38240ad4ab5e3c580000000000000295225488120000000000000000000000000052a44a91024000000000000000000000000408c0234e1c12046011a70e0902b52ad78f16

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨2,0,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨2,0,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1280

namespace Seven.GateStar.Bank

theorem r011203135 : AllLabels ⟨0,1,1⟩ ⟨2,0,3⟩ ⟨1,3,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs203F.fits Hubs135F.fits Hubs011N.sound Hubs203F.sound Hubs135F.sound true 0 Joint.F1280.selected Joint.F1280.complete

end Seven.GateStar.Bank
