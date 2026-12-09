module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs335FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2989

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs335F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x664ea489789800, 0x646993f1987214, 0x6830466a651a80, 0x672ea4f255224a,
   0xd3a46cd4c9d0d24d, 0x68cf15b9d47c06, 0x69b234a9f82e0c, 0x6631675250c24a,
   0x67af67220cbe0a, 0x6511675244c44c, 0xd3db6a3468dc1407, 0xcea38ee4a1c89831]

def area0 : Nat := 0x50e160af8b1408589048d78b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x684b73e17c1401, 0x67afc78a182802, 0x646db509684204, 0x610f26cadcf83e,
   0x6993991335284c, 0x6571c772c53e43, 0x68cb74a970500a, 0x67f208ea910069,
   0x672ee4ea51144a, 0x62cf974a80ee61, 0xcae1ae1692dcd243]

def area1 : Nat := 0x4c100e440002b40021370102

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨3,3,5⟩ true 2 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨3,3,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2989

namespace Seven.GateStar.Bank

theorem r133335124 : AllLabels ⟨1,3,3⟩ ⟨3,3,5⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs335F.fits Hubs124F.fits Hubs133N.sound Hubs335F.sound Hubs124F.sound true 2 Joint.F2989.selected Joint.F2989.complete

end Seven.GateStar.Bank
