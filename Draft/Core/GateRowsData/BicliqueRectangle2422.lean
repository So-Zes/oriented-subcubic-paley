module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs404FSound
public import Draft.Core.GateRowsData.Hubs553FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2422

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs404F.chart Hubs553F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x33e681903810, 0x66116401ec5c10, 0x310210c84010, 0x2b4522490424,
   0x69f0f6625d2607, 0x30962acd3a49, 0x2bb420c81c08, 0x66b0164319244e,
   0x690c83d11c1208, 0x3095a1ec8008, 0x34f8fa90f443, 0x5e8bb528c84408]

def area0 : Nat := 0x1b6d2db17945b70a283bb1ad51ff16c07b70aa83df1aed65973bed3f2fab1cf1bec5010008e6f3eac79e0e2a907722fdef

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x33084bc0ac20, 0x66109190802408, 0x33e9347cb210, 0x3257aad8f420,
   0x2c2421904008, 0x30f6b2ed0846, 0x317761909241, 0x594b24f9642009,
   0x666bf3d9645220, 0x66b0241990b220, 0x2f548a08b208, 0x33e933314852]

def area1 : Nat := 0x25a053000095eb4d800002521d7004a975917ad40004015e7129c4fcbcdc421a49539f94dc75438c000507315edb88c4bd

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x676c83f9644007, 0x66b2a81358b220, 0x2d05e9e8c810, 0x33a972d12433,
   0x34c683202008, 0x309642510e20, 0x33e68301184e, 0x343963010433,
   0x602f4470c82410, 0x66f333d0d84012, 0x67d3d7f324822e]

def area2 : Nat := 0x230bee2b304a711044b42009ec41bfc4914020ac62a5844104235dd41021fe02421058a690d4a0821bc9427dd5048b5df

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,0,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,0,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2422

namespace Seven.GateStar.Bank

theorem r034404553 : AllLabels ⟨0,3,4⟩ ⟨4,0,4⟩ ⟨5,5,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs404F.fits Hubs553F.fits Hubs034N.sound Hubs404F.sound Hubs553F.sound true 2 Joint.F2422.selected Joint.F2422.complete

end Seven.GateStar.Bank
