module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs113FSound
public import Draft.Core.GateRowsData.Hubs535FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2343

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs113F.chart Hubs535F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x32c489f8c258, 0x33391c1186b1, 0x3065ba003e0d, 0x2f06aa58b03f,
   0x2f075130220e, 0x610f0592483010, 0x2f25ba647e35, 0x32b91970801f,
   0x3233c1645007, 0x33397add6213, 0x2f051a59221c, 0x32e4ca38d458]

def area0 : Nat := 0xdf6e78f9c2ffee1418483d72e78b1923de770827abdf2efadee7ed9afe6ef8ace7df96feeee9bfe7958ff43ce936a2a39a

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x33391200b22e, 0x3315ba00b22d, 0x3237c32d8c79, 0x2f05b9e8300e,
   0x33d7a160601c, 0x32b91a00a247, 0x32b58a48c240, 0x299489f8aa54,
   0x646ea4c9741007, 0x33d95ba9880e, 0x3336bac84013, 0x333841403e08]

def area1 : Nat := 0xf29e083ae2628bb6a638bca3c000a72f28ffebc0800202802b691f19ff56803ba1bfbfb00ffb7eb1c0003fdbd0df74cc38

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x67b015fa08bc55]

def area2 : Nat := 0x402001000000000000000000000000000000000000002001

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨1,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨1,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2343

namespace Seven.GateStar.Bank

theorem r034113535 : AllLabels ⟨0,3,4⟩ ⟨1,1,3⟩ ⟨5,3,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs113F.fits Hubs535F.fits Hubs034N.sound Hubs113F.sound Hubs535F.sound true 1 Joint.F2343.selected Joint.F2343.complete

end Seven.GateStar.Bank
