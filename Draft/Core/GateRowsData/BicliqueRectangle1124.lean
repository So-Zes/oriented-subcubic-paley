module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs013FSound
public import Draft.Core.GateRowsData.Hubs502FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1124

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs013F.chart Hubs502F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3469029d0a18, 0x68cff2a0f0602d, 0x31263228c20a, 0x6708d3a8d46228,
   0x68eee7128c3418, 0x69d0e6a16c6010, 0x336893c46229, 0x6a3228e3514e8a,
   0x624e97198cc418, 0x3368aa6cee61, 0x68d12620ec1806, 0x6970e789d0601f]

def area0 : Nat := 0x9eebfbf9eaadaff63d693f6bceb7be3fd8e5a4c7b2820b50cb40ed8b862ed83b6ae108b4acc21b62cc21820ad0bb6ae108

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x69d2e893c1865b, 0x670dc519d8c228, 0x624c34fa143008, 0x5fee64e214a830,
   0x6970e6cad4d41b, 0x67121873717c28, 0x346672286230, 0x35166a28a22d,
   0x696be3e0e83013, 0x697065f214a226, 0x66ce56e26ca830, 0x670e04a0f46005]

def area1 : Nat := 0x5004000cc343080000000dc2410c00030018c200005c25401df274811d03d0bf6664890001d987d225999d244805005c03

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x696d958220e230, 0x66f176318cb428, 0x34e8ab511a18, 0x3467ea286211,
   0x3384d9cc8c28, 0x670ff6226d2661, 0x5fa9c3b0c42205, 0x696be3e0e83008,
   0x696de6e2f90a51]

def area2 : Nat := 0x8a2a208000220800027399eec41100022080002739000008200000002008803200c003165c802000c59700000000002082

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨0,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨0,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1124

namespace Seven.GateStar.Bank

theorem r011013502 : AllLabels ⟨0,1,1⟩ ⟨0,1,3⟩ ⟨5,0,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs013F.fits Hubs502F.fits Hubs011N.sound Hubs013F.sound Hubs502F.sound true 1 Joint.F1124.selected Joint.F1124.complete

end Seven.GateStar.Bank
