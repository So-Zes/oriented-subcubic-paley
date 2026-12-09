module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs041FSound
public import Draft.Core.GateRowsData.Hubs112FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F919

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs041F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3568eaace639, 0x35680390e401, 0x3568eb91563d, 0x632e456aa4e43d,
   0x63ae3561c80803, 0x31d722887202, 0x344559c87204, 0x356722b0e400,
   0x3568e9c87202, 0x3528e3995404, 0x6711e833913800, 0x356722ac7201]

def area0 : Nat := 0x5f26da1de77389f69ec83d4265e7caa7189762edad7baff695f26fabde7778bf69ec83d4265e7daaf58b7e2fdaf7baff69

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3538f2b0e43b, 0x5bec9559d47404, 0x63ac6541d8c235, 0x699228f3913801,
   0xd2e3ca93b1d0c01b, 0x31e722b47a01, 0x356721cc7401, 0x355711d87405,
   0x63ae43b0f87402, 0x3568eb6ce43b, 0x2e4559c87a26, 0x3398eaac7400]

def area1 : Nat := 0x6708928824a78ac434108b48e1ab960bd1f6502d235fcc98323081288e6a38ac436108b48e1ea8e6b11d0002d231ecc882

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2e6561c87604, 0x696e461a70e639, 0x5f8ee731c87623]

def area2 : Nat := 0x2c23000000000000005e8420000000000002ca30e800000002c2300000000000000024000000000900002c230000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,4,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,4,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F919

namespace Seven.GateStar.Bank

theorem r004041112 : AllLabels ⟨0,0,4⟩ ⟨0,4,1⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs041F.fits Hubs112F.fits Hubs004N.sound Hubs041F.sound Hubs112F.sound true 2 Joint.F919.selected Joint.F919.complete

end Seven.GateStar.Bank
