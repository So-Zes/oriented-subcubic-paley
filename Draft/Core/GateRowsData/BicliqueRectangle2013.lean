module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs334FSound
public import Draft.Core.GateRowsData.Hubs523FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2013

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs334F.chart Hubs523F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31e733007a27, 0x3508c3953433, 0x638e54d9d80401, 0x308732a1163d,
   0x63ca8399187630, 0x6a34b8d409580f, 0x5a2ad3b18c5801, 0x35372a207617,
   0x5d8e6542407a30, 0x5c2c33b0ec1401, 0x348541d87a24, 0x35387b98e62c]

def area0 : Nat := 0x8434000ef7edff7ffffff5ae7ffffff610dfffe10dffffdff00010c6bdb5fff7fdfbefefffdefffffbfffffdfef7ffcffd

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3518c2b0cc0e, 0x31e731c8742e, 0x69ce53b0e82802, 0x61ae53a0ec4204,
   0x3518d2b4e607, 0x35199394da23, 0x31a8334c7615, 0x3538d399580e]

def area1 : Nat := 0x310d6518497d77b59ed678496125310cc430001651e03000000026220001451514682fddfee2fe031451e57797f

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,4⟩ ⟨3,3,4⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,4⟩ ⟨3,3,4⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2013

namespace Seven.GateStar.Bank

theorem r014334523 : AllLabels ⟨0,1,4⟩ ⟨3,3,4⟩ ⟨5,2,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs014N.fits Hubs334F.fits Hubs523F.fits Hubs014N.sound Hubs334F.sound Hubs523F.sound false 2 Joint.F2013.selected Joint.F2013.complete

end Seven.GateStar.Bank
