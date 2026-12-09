module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs103FSound
public import Draft.Core.GateRowsData.Hubs232FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1183

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs103F.chart Hubs232F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x199bc8f255, 0x33a7d238540e, 0x341842c90e79, 0x2f23c9544c0a,
   0x34f964051c55, 0x331923896a0e, 0x32c7fbe1d647, 0x333842e4b855,
   0x333923c9bab2, 0x2fa75aa51c1c, 0x34595bad2c8e, 0x32c67ab87e1e]

def area0 : Nat := 0xde7c292db4fff75f5b6d7fffd4c2c214292df7f085de5fdebfefff3ffcfff7ffcffffffdfc00025a5715a6bf907ba5ff3f

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x35575a59180d, 0x1843c8f255, 0x3085c9e47c1c, 0x3456b2389807,
   0x3085c2248e1c, 0x2fa67afc980e, 0x32c65a007616, 0x32c8a3e88e27,
   0x6632489b8c4822, 0x348793016479, 0x31b792a8f855, 0x341922e51c07]

def area1 : Nat := 0x2bab2d50823bdd00029aa62d80008c2210829018b62bab2d57de7f79bfa6fedfde4fe9ffe775938a55d05d640007fe6fed

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2da4b9ac801c]

def area2 : Nat := 0x8000000000200000000008000000000000000000000000000000000000000000000000000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨1,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨1,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1183

namespace Seven.GateStar.Bank

theorem r011103232 : AllLabels ⟨0,1,1⟩ ⟨1,0,3⟩ ⟨2,3,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs103F.fits Hubs232F.fits Hubs011N.sound Hubs103F.sound Hubs232F.sound false 2 Joint.F1183.selected Joint.F1183.complete

end Seven.GateStar.Bank
