module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs454FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2350

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs131F.chart Hubs454F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x691016b294c84e, 0x34f80b58d62a, 0x675016ea910e25, 0x69ede520cc461c,
   0x675166ea24c825, 0x3486ea7c642d, 0x34a7d300d619, 0x62cda64274b819,
   0x69101521acce4a, 0x5fca7331486415, 0x33780990b829, 0x317642910e1a]

def area0 : Nat := 0xfe7ff97ff7ff9fff3ffdbff3ffc7d417c83fe6d7c5fe2df8bde2dfdb766ff8bdf6f79b7f0f1081249dcb9c201925a0df8b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6910f7a3312a2a, 0x690a435948642b, 0x61ec83597c6411, 0x674dd439485609,
   0x61ed5458cc5426, 0x33364290a42c, 0x691016b3014a25, 0x602dd5e0c82008,
   0x614d6601905623, 0x69ed65e990642a, 0x691014721cb812]

def area1 : Nat := 0xda0f6896c27d8b8202f1bea2c208e62f389d204b8a0000000968f903f68ff2bbeeefb9a7afc83fea4180a60e50bb6ac000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨1,3,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨1,3,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2350

namespace Seven.GateStar.Bank

theorem r034131454 : AllLabels ⟨0,3,4⟩ ⟨1,3,1⟩ ⟨4,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs131F.fits Hubs454F.fits Hubs034N.sound Hubs131F.sound Hubs454F.sound true 2 Joint.F2350.selected Joint.F2350.complete

end Seven.GateStar.Bank
