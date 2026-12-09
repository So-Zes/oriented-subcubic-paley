module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs134FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1000

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs134F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18eb915672, 0x1ab394e439, 0x1ab4758cab, 0x18eab07206,
   0x31d722b53872, 0x1722ac7c02, 0x1ab3915a39, 0x1ab2ace404,
   0x1ab43d906b, 0x1599c8c200, 0x1ab390dc00, 0x1ab310e449]

def area0 : Nat := 0xfff5ddb3f7ddff7ebcffb17ea5bf7f7d5e737fc7db77fcffffefddfb7f7dfff7ffdffb5fee5bf7f7d5ff7ffc7db7ffcfff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1ab4755672, 0x1ab475c801, 0x192b913672]

def area1 : Nat := 0x14fd7db7b708e647b99415fa54ff000096a10846595ef0df6149c7193b5084204a89000fa0000000096a10846591ef09f6

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1000

namespace Seven.GateStar.Bank

theorem r004134111 : AllLabels ⟨0,0,4⟩ ⟨1,3,4⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs134F.fits Hubs111F.fits Hubs004N.sound Hubs134F.sound Hubs111F.sound true 2 Joint.F1000.selected Joint.F1000.complete

end Seven.GateStar.Bank
