module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs013FSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F572

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs013F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd1df6e24e1e0b00b, 0xd15d2e73e8d44a13, 0xd1de09c2d0d41e0b, 0xd1de0ac428dc3c0f,
   0xce1f6de3f160501e, 0xc0de0d94f8d45a1e, 0xc49feca3a15c900c, 0xd0df0d8389b4a417,
   0xcadb0a53613c7824, 0x17f3c5b099481482202, 0xcae30e83c1b43c04, 0xca5e0a72c1181602]

def area0 : Nat := 0xd738000f3a8be8

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd49f6cb3e160501e, 0xd1638f1771f4260b, 0xd4a5703741b43c04, 0xcd604f33c1603c0b,
   0xd1de6e84e1d8bc29, 0xcade085380dc320f, 0xc4596a73e178660b, 0xc45f6f34e1e06e0b,
   0xca5e0a7381288c0b, 0xd1de0e64e22c6a0f, 0xbe19aa54a9f4560c, 0xd0e54f34c90c4a11]

def area1 : Nat := 0x7ac40001654013

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xcadfcf63f95c4419, 0xca58caf3e97c5213, 0x189378cc5e2b8ac1a02, 0x162a71167d2f0942604,
   0x19c3cdbc8b1987c3201]

def area2 : Nat := 0x803404

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F572

namespace Seven.GateStar.Bank

theorem r002013424 : AllLabels ⟨0,0,2⟩ ⟨0,1,3⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs013F.fits Hubs424F.fits Hubs002N.sound Hubs013F.sound Hubs424F.sound false 2 Joint.F572.selected Joint.F572.complete

end Seven.GateStar.Bank
