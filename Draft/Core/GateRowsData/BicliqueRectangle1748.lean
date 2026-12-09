module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs140FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1748

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs140F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a9c715270, 0x1aa46cec38, 0x1a91c47c27, 0x1a938cea3e,
   0x1aac715c70, 0x30d729c47c1a, 0x35071aa49028, 0x32e729c04c0d,
   0x171aa4ea3e, 0x2a91c0d84005, 0x319711d45818, 0x34c8ab80e806]

def area0 : Nat := 0x12d01868435fff30873dffffe002cde5a7b77f5251b7ffcdf92d80828424ffeb08f3dfb7be0028da486af7fc000b7bfcdf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2b33b0e05e1f, 0x3508f38d5446, 0x1a8465c403, 0x35489bf5c0ad,
   0x1a946d5c38, 0x18cb887006, 0x18c2fce23e, 0x318551bc6203,
   0x3358e2a0ea0a, 0x354702a46014, 0x1aa3811006, 0x1a842dc63c]

def area1 : Nat := 0x16c22180422b620000f792da00000002afb98ee2185dac33006402100febd732088e785ce482210416fb09400004e6c3b0

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨1,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨1,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1748

namespace Seven.GateStar.Bank

theorem r013140111 : AllLabels ⟨0,1,3⟩ ⟨1,4,0⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs140F.fits Hubs111F.fits Hubs013N.sound Hubs140F.sound Hubs111F.sound true 0 Joint.F1748.selected Joint.F1748.complete

end Seven.GateStar.Bank
