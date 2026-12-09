module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs043FSound
public import Draft.Core.GateRowsData.Hubs210FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1061

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs043F.chart Hubs210F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd19faa3, 0x1a728ca219, 0x17eb0c500d, 0x1351443003,
   0x1869a8601a, 0x19c1a89418, 0x16a30ca205, 0x16a1a84001,
   0x1a318c3002, 0xcda2a9b, 0x1518d45001, 0x19b2343002]

def area0 : Nat := 0x3dfffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x17eb183003]

def area1 : Nat := 0x325dc974000c9740000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| area1) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F1061

namespace Seven.GateStar.Bank

theorem r005043210 : AllLabels ⟨0,0,5⟩ ⟨0,4,3⟩ ⟨2,1,0⟩ :=
  Masks.labels Hubs005N.fits Hubs043F.fits Hubs210F.fits Hubs005N.sound Hubs043F.sound Hubs210F.sound Joint.F1061.complete.read

end Seven.GateStar.Bank
