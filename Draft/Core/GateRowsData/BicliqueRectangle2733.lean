module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs044NSound
public import Draft.Core.GateRowsData.Hubs223FSound
public import Draft.Core.GateRowsData.Hubs433FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2733

def table : Masks.Tables := Masks.Tables.stored Hubs044N.chart Hubs433F.chart Hubs223F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1731cc7a01, 0x3548d3955874, 0x311561d87c0c, 0x630de541b40c02,
   0x3518cb85583b, 0x3508c1c07a01, 0x328459b4b621, 0x3518db955876,
   0x3186f1b4b804, 0x332873857802, 0x2e645a187a02, 0x618e1469d0823c]

def area0 : Nat := 0x8a800000029f6afaa9720ff8000a5c83faafa8170afa8084309c000611dd770001956dd24000719f44175db575fdbfd77

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3348d3947614, 0x35172a68ec0a, 0x34972afd5a76, 0x2ff5e8c44214,
   0x351732b15075, 0x614e13a0e0561c, 0x3328bc317c43, 0x3539b429ca3b,
   0x2de6d9cc7a04, 0x34a8bb353e43, 0x692e03a0e8320e, 0x3558d394e83d]

def area1 : Nat := 0x10850505c51e6b44116f5292171c7bf5f6d5495e595cd567a10800000000088800642110800000000420800442010806a8

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x355540f07404, 0x3528d9d07a01, 0x31c70ab8e602, 0x34473250e83d,
   0x3538f3947c16, 0x624e7499b4b633, 0x5a6bc541781c02, 0x2e2541cc7402,
   0x31b70ab0e63b, 0x3558d2b0ec3b, 0x34d6c2f47622, 0x3288c2a0e63c]

def area2 : Nat := 0x1000000002e488932a4001222488902e48881084001021029c0001202000329ef6580000001e060a3329e8650094

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x2d94d968862b, 0x351729d87419, 0x318732947a01, 0x2e1561d87625,
   0x3378627cfe43, 0x3378bb35827f]

def area3 : Nat := 0x200200020020000000e5a1040a122848c5a000045829620000000000200200000000000000000000000000000002962

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,4⟩ ⟨4,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,4,4⟩ ⟨4,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2733

namespace Seven.GateStar.Bank

theorem r044433223 : AllLabels ⟨0,4,4⟩ ⟨4,3,3⟩ ⟨2,2,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs044N.fits Hubs433F.fits Hubs223F.fits Hubs044N.sound Hubs433F.sound Hubs223F.sound false 2 Joint.F2733.selected Joint.F2733.complete

end Seven.GateStar.Bank
