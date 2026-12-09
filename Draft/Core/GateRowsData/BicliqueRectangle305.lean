module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs132FSound
public import Draft.Core.GateRowsData.Hubs153FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F305

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs132F.chart Hubs153F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1672491445, 0x17ea544405, 0x1a32b8c211, 0x19b2148c22,
   0x195458ea5a, 0x1aaa8cc20c, 0x1713391422, 0x18aa9cee69,
   0x1a5c80d44a, 0x1953f54e61, 0x16e114780c, 0x17eaa8dc45]

def area0 : Nat := 0x7e6c7974eedb98367478b243ca9b7a3979d3650f3f7e9dfbf1e697a7564c11b36fcf8f764551b765479f36005991e1c9883e6cb974e7c9af34fdbaf766dd1b160cd9b042c1b72e3df9f226c986066d7881c3cf8e103cd930ffc1fbfe2eddf3e6edef2be7e845e7f58f047dfaf37ec59257a75b3d02e5df262cdfb060c9fd0fffd80166468f2620a912e5d397262c93bf6afdfb17af5eb37ef582065cb873e7c893260019b122fd6f366ece8

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1702508a2a, 0x16e20cde61, 0x19fba58664, 0x1519286c28,
   0x1a3bd9468a, 0x1a346d1411, 0x1631887822, 0x1a048da8b5,
   0x1979dc6a14, 0x17b1f0e422, 0x1aa4be0eee, 0x18ebe59c45]

def area1 : Nat := 0xfe404fefe67f92fe3c387361e74b9e3c3af117e0249e39688c72d5eb5ebd59e176c55ffe29793971d9add61450f0a1c7881c2df8c3ebc503830442b13af38b77a93a35e7048b0e05680df066c61e265d386103c323447c890297ca0e49f8f0818c2712277cb5a3449f52ba78e95ad1cb162d58b46004d18346de856664487723585121c3871a255eb7f0ffc3d40c4c8942e5cb1e04c801e64380112240081287881839780166d4ae1620122

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a9254a230, 0x1953f5845a, 0x18ca6d0661, 0x1aa371460c,
   0x1979506a2f, 0x174b54ce22, 0x18aa14d611, 0x183bc13621,
   0x17eba59430, 0x16bb391461, 0x19b455c054, 0x17cb39067a]

def area2 : Nat := 0x76fcea046e91fbbf3e1e2b7ac0a99b0a1ef4072380bf9ab821c8e1abdf2c01a944655fb60280907aefe0d73e5cf9fbc5eb376ca8a377c11e010b57e910152a668719b4528540942a548030e4e3870f1ba7e341827600c972aa41944602d1a040209b266efc2077cd880ce1fab7aa989b060ddd342e48115247da900a5deb93a349a326c08136689932ea89ff760440054254296240981024c00971e7489d3a407bb30e5c396243050024e81

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x197c54f014]

def area3 : Nat := 0x522400940014801200000000000800000000000000000000000000014000000000000812000080020000500000000000000000000000000000000a000014890025000520000000000000020008000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,3,2⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,3,2⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F305

namespace Seven.GateStar.Bank

theorem r001132153 : AllLabels ⟨0,0,1⟩ ⟨1,3,2⟩ ⟨1,5,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs132F.fits Hubs153F.fits Hubs001N.sound Hubs132F.sound Hubs153F.sound true 2 Joint.F305.selected Joint.F305.complete

end Seven.GateStar.Bank
