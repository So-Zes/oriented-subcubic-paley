module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs040FSound
public import Draft.Core.GateRowsData.Hubs412FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F633

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs040F.chart Hubs412F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xbbd26802390c1203, 0x5eef13e1683809, 0x5e2943b16cac1c, 0x5daa9461081800,
   0x660f7773915c43, 0x52e923f958560a, 0x5e2e23e1682008, 0x568ad461683a11,
   0xcaa327f2b080300e, 0xca9dac93d1645a14, 0x650e5429ecb407, 0x5eaef4710c6621]

def area0 : Nat := 0x103146c49fc10c08a803c58b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5d6933f998ac0a, 0x64efa78accb452, 0x64d09721fcb206, 0x6a730739f04409,
   0x60af473a50f40e, 0x630e55510c702b, 0x65f097017caa21, 0xd523aee632008c14,
   0xd49ceb42b0f80a03, 0xc75e4a33f9181c0a, 0xd199aab461543814, 0xd59fae73c90c4207]

def area1 : Nat := 0x4e9028058c162051116b0000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F633

namespace Seven.GateStar.Bank

theorem r002040412 : AllLabels ⟨0,0,2⟩ ⟨0,4,0⟩ ⟨4,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs040F.fits Hubs412F.fits Hubs002N.sound Hubs040F.sound Hubs412F.sound true 1 Joint.F633.selected Joint.F633.complete

end Seven.GateStar.Bank
