module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs304FSound
public import Draft.Core.GateRowsData.Hubs553FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1997

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs304F.chart Hubs553F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x32676248920e, 0x2f25a1acac15, 0x33e82bd16408, 0x62aec190802008,
   0x32e92a94ae27, 0x3055d9ec5608, 0x2f7761244010, 0x5f8a64821c942a,
   0x2f5479644620, 0x650ec491fc8208, 0x5f2ec66a089210, 0x68ae86ea851a23]

def area0 : Nat := 0x16e00002980cc4800eafb37d24832b90cc4bfecaf83fc2efe90b8000000256f086214d79f84228535e7e79fa14df9fa42e

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x672cc642489220, 0x66cc8490802008, 0x65d0c7a2349823, 0x60ae960a44b215,
   0x30369aecf42b, 0x3457abb0d81e, 0x3057a2e4f408, 0x64ef34f25c3810,
   0x694fc599702a0f, 0x33e7f3cd662c, 0x305599ecb215, 0x2ef5da90f410]

def area1 : Nat := 0x10800003491000010c4a2820a4631080463128a0829080945e210e03fa160000534c6be00904911a6d65c534f67ff16

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x53664248802008, 0x526922b91c2008, 0x6550265a4d0e20, 0x65d0559a48b20f,
   0x656cc652086410, 0x648a53d1644011, 0x33e92aec400d, 0x3489f3d0ac20,
   0x302601b4b215, 0x68502749709015, 0x64cf66ea987e08, 0x62eec49a490607]

def area2 : Nat := 0x82034d04d3276a908945092870848f210044012080d2977fa0001050000008200032d34104082cb4c241414105100010d3

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6913682a7c5417, 0x62697462048808]

def area3 : Nat := 0x20010000000000000000008400000000000000000008400000000

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,4⟩ ⟨3,0,4⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,4⟩ ⟨3,0,4⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1997

namespace Seven.GateStar.Bank

theorem r014304553 : AllLabels ⟨0,1,4⟩ ⟨3,0,4⟩ ⟨5,5,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs014N.fits Hubs304F.fits Hubs553F.fits Hubs014N.sound Hubs304F.sound Hubs553F.sound false 2 Joint.F1997.selected Joint.F1997.complete

end Seven.GateStar.Bank
