module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs025NSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2327

def table : Masks.Tables := Masks.Tables.stored Hubs025N.chart Hubs303F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨343,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19d3e9d41c, 0x19133d0040, 0x1a0bad1c0e, 0x3247591c540e,
   0x2f6792c8ca55, 0x2b94711c461c, 0x19233d0040, 0x32a843c8f236,
   0x1a633d0040, 0x1a42e4f244, 0x33a592008407, 0x348842e4b850]

def area0 : Nat := 0x83fc051ffa0241ff8007fa010300fa0bd79ffffffdffffffa201006801abfd6ffffffff7ffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 343) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x196358f255, 0x33375a848a1c]

def area1 : Nat := 0x8c001c6a20000000000000003680060006d008c023cf00000000000000000290000000da032800014000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 343) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,5⟩ ⟨3,0,3⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,5⟩ ⟨3,0,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2327

namespace Seven.GateStar.Bank

theorem r025303444 : AllLabels ⟨0,2,5⟩ ⟨3,0,3⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs025N.fits Hubs303F.fits Hubs444F.fits Hubs025N.sound Hubs303F.sound Hubs444F.sound false 1 Joint.F2327.selected Joint.F2327.complete

end Seven.GateStar.Bank
