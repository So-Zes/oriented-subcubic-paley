module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs013FSound
public import Draft.Core.GateRowsData.Hubs415FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F570

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs013F.chart Hubs415F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66304672650603, 0x656e9551e0b022, 0x6a51e701cc7805, 0x5e099429d08c11,
   0x6a91e76385543b, 0x6ab18732a8e23c, 0x65704672c48a06, 0x634f1571d07413,
   0x6aae6380e81004, 0x6a91a71aa07c05, 0x6a507740dc1806, 0x652e53b9d8b022]

def area0 : Nat := 0x7fd5040ff79bfc

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6aae1561d0b41f, 0x6a2c5551d4b022, 0x6a4e3569d07006, 0x634e6561c4762f,
   0x6a11c732887a02, 0xd4e34e5380f03e1e]

def area1 : Nat := 0xe8288029e86c03

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F570

namespace Seven.GateStar.Bank

theorem r002013415 : AllLabels ⟨0,0,2⟩ ⟨0,1,3⟩ ⟨4,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs013F.fits Hubs415F.fits Hubs002N.sound Hubs013F.sound Hubs415F.sound false 2 Joint.F570.selected Joint.F570.complete

end Seven.GateStar.Bank
