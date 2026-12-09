module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs355FSound
public import Draft.Core.GateRowsData.Hubs413FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2423

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs413F.chart Hubs355F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x30b6a2186017, 0x32b86afca237, 0x151984a228, 0x3367ebc18e61,
   0x1a7518d418, 0x34d7c30cd467, 0x31463a28c236, 0x16e228c461,
   0x348642705a28, 0x34d86b0cd464, 0x30d619aca228, 0x34d9b3a9364d]

def area0 : Nat := 0xde7ffcfdeff79ff6bfdcfd6ba5bfcefb50f77becab7c94f8ede7ffdfdeff79ff7bfd4fdffe5bfcefbd4f77bec6b7df4bc8

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x18ab518628, 0x348430fc5e18, 0x34e6e3593637, 0x31551a28b037,
   0x2fd6e190a230, 0x3466a2286418, 0x3368ab0d0e6a, 0x2c8519a8c228,
   0x3465f98c4c0e, 0x31275b6cce30, 0x600db61a910c40]

def area1 : Nat := 0x7f8eb884c23bc6574328a5d275b8d9679cf73cef8b5f6cbef3f82f8a5a0dbc1574188259025bad9271cd73caf8a5b4dfeb

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2423

namespace Seven.GateStar.Bank

theorem r034413355 : AllLabels ⟨0,3,4⟩ ⟨4,1,3⟩ ⟨3,5,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs413F.fits Hubs355F.fits Hubs034N.sound Hubs413F.sound Hubs355F.sound true 1 Joint.F2423.selected Joint.F2423.complete

end Seven.GateStar.Bank
