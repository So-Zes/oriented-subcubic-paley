module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs043FSound
public import Draft.Core.GateRowsData.Hubs241FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F668

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs043F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x624f0662148610, 0x650f553a48fc1a, 0xd4dfc7c330cc4403, 0x66ede4aa0c8a08,
   0x64cfe52a34940c, 0x655176e28d140a, 0x68cc64f9e88c22, 0x689057727c9414,
   0x688e7361488630, 0xd0d8aad2d0cc2205, 0xc79e2c5529981806, 0xca1c4d45820ca830]

def area0 : Nat := 0x10837d8820dfbfb7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x66d1573a6cc630, 0x655176720cbc10, 0x64cfe7a1fc9425, 0x5eaf1749f0280c,
   0x68928761fc9430, 0x65f26739fc9410, 0xd1e08cd519986008, 0xbb16292218ec360a,
   0xc4de893429488618]

def area1 : Nat := 0x840000d9ec00020514d1

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,4,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,4,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F668

namespace Seven.GateStar.Bank

theorem r002043241 : AllLabels ⟨0,0,2⟩ ⟨0,4,3⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs043F.fits Hubs241F.fits Hubs002N.sound Hubs043F.sound Hubs241F.sound false 2 Joint.F668.selected Joint.F668.complete

end Seven.GateStar.Bank
