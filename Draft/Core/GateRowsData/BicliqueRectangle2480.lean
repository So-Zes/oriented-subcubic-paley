module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs232FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2480

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs232F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x333823ad1c47, 0x32e8434d6a8e, 0x3347ebc8f255, 0x32c88be8f058,
   0x33375ac91c28, 0x32c87a58f207, 0x2f44b1a0861c, 0x2fa782692c78,
   0x5f0cf400c8400d, 0x610eb59200c816, 0x667228133d70b7, 0x3337c34d9eb1]

def area0 : Nat := 0x45506be0002ceeb9f3ffff3feefffffa08effffdb6f358fff55495268cee87b0003a6f2ffb555884fadff9df9ffffffd7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x33d7930d063f, 0x33d7c3ad6028, 0x5f4e964a58fe7e, 0x69acd3f914400e,
   0x33175ac91c47, 0x3488433cc840, 0x32c7d3a8aa0e, 0x30875a38ca47,
   0x666cf401988e2d, 0x333842008027, 0x301642c90040, 0x34885bc8f207]

def area1 : Nat := 0x75942ba92df39f8410000df7d6f6c63f79fdf755f25ffebfe000008600017dfb48c7fe5cd49ae5edf7b7ad3dffd9ad52cb

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x301792fcaa0e, 0x32f91a648e18, 0x30d65adcf245]

def area2 : Nat := 0x484000000000000000a50000000000002504841040339c00000000002298000a0068632008802221e803821cc61

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2480

namespace Seven.GateStar.Bank

theorem r034443232 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨2,3,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs232F.fits Hubs034N.sound Hubs443F.sound Hubs232F.sound true 0 Joint.F2480.selected Joint.F2480.complete

end Seven.GateStar.Bank
