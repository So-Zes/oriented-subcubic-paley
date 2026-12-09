module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs403FSound
public import Draft.Core.GateRowsData.Hubs535FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2029

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs403F.chart Hubs535F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31971244980b, 0x31b7838c7c13, 0x2ae3a9607c1f, 0x199c21d679,
   0x354701e0260d, 0x3558daa8e00d, 0x30b55265223c, 0x34d3a9305e1c,
   0x3528e380e03e, 0x2fa759f43803, 0x17d2388e07, 0x34d99c216eaf]

def area0 : Nat := 0x88b5fdcffe537f6ffaffd7fd94be67ffffe76f7fffff00000888c2d7ff7153b8f17ffe56ec3c7bfff7c39f17fffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3419ec21720b, 0x3318db895c75, 0x31c712652278, 0x34471b2d3275,
   0x324589549a07, 0x2ea55244780f, 0x354751c4981e, 0x33d783a8ea3c,
   0x31c702f95213, 0x1a0bac8e0e, 0x2f0349307805]

def area1 : Nat := 0x886504100027b200001b0c7e600941041b006c11f188677fb9a6d0410002a6d08405f2e96c3700583a6d1fcb049ffff5fb

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,4⟩ ⟨4,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,4⟩ ⟨4,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2029

namespace Seven.GateStar.Bank

theorem r014403535 : AllLabels ⟨0,1,4⟩ ⟨4,0,3⟩ ⟨5,3,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs014N.fits Hubs403F.fits Hubs535F.fits Hubs014N.sound Hubs403F.sound Hubs535F.sound false 2 Joint.F2029.selected Joint.F2029.complete

end Seven.GateStar.Bank
