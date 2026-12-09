module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs041FSound
public import Draft.Core.GateRowsData.Hubs111FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F918

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs041F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab475c8ab, 0x1ab474e439, 0x1ab390e43b, 0x18b3747223,
   0x1ab320d64e, 0x18eb58d632, 0x19d3910e2a, 0x18b1c8b815,
   0x1a7c3d8010, 0x1ab4747400, 0x1a7aacc84e, 0x19d4756639]

def area0 : Nat := 0xff47fabff6ffc9fefffb3feee7fbffa7ffb3feffffffeffdbbe37debde6ffbbf63fdbbffffdcfffffffffefefff7ffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x31d72320d606, 0x18cab8e802, 0x1722ac7a00]

def area1 : Nat := 0x2a28000000338b042408800020090a2810922224010a08e03673800000000006718088000000008318426338000000a100

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,4,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,4,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F918

namespace Seven.GateStar.Bank

theorem r004041111 : AllLabels ⟨0,0,4⟩ ⟨0,4,1⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs041F.fits Hubs111F.fits Hubs004N.sound Hubs041F.sound Hubs111F.sound true 2 Joint.F918.selected Joint.F918.complete

end Seven.GateStar.Bank
