module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs344FSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3018

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs344F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6ad086eac8b839, 0x674fa559ac9c39, 0xc21e4b5390e45423, 0x69f0873300cc15,
   0x6591d80b590039, 0xcda34dd662c8b810, 0xcea489f35938803c, 0x698fa6b2a12280,
   0x610b23c970aa23, 0x69ef24f9c86215, 0xcf648e44e9889240, 0x692fa7a2909c4c]

def area0 : Nat := 0x4790002a75fbfe2ca8194471dffe8407fbc77a235800000004ff0000b7810a810a2ff8000bbfccdf37fe001

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x667086021c4600, 0x5bab2391704600, 0x6a1016b2692c4e, 0xd05facf522009c40,
   0xc59fecf65258e454, 0xd3e0cf272254540e, 0x5ccdd59a1cb821, 0x64d1867a91244e,
   0x69f08591e47215, 0x675248c3853a35, 0xd2e74fa5ca00e839, 0xc19c8c54f9e44621]

def area1 : Nat := 0xa1b400004a596a12074c112dc411f7bc87031f4000e5ff96d0298000000336c000000041840a6c11924503382968a781b6

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xc21c8c0439686615, 0xcb1c8a74e9dc8036, 0xd1e74fa77200ca39, 0xcce10f67921c1401,
   0xcb248d6542510077, 0xcfe4aec5218c9c35, 0xcde2cd65ca00e26b, 0xcb214f874b597a80,
   0xcfa3b056b275224e, 0x6ad4872258d640, 0x66708723755687, 0x69f08439c8b815]

def area2 : Nat := 0x40860000d6f07fc009032817914f0000000000008218ff0000000000149783f20fe06600d201c244d4264a48

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6910a4b244d659, 0x6670872300aa23, 0x6692c8c290d64e, 0x691226f358d659,
   0x602d65e1e8bc4e, 0x680f45222cd64e, 0x6670872300aa19, 0xd2202e967af4c440,
   0xd2214cf522350031, 0xcfdd8b8521d0c44e, 0xc2198c0410cc4600, 0xd2602ca612909c31]

def area3 : Nat := 0x226a0000000000000089b8258010000000002e8414400c000085024820182da092809228606591a5e04a1414

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨3,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨3,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F3018

namespace Seven.GateStar.Bank

theorem r133344424 : AllLabels ⟨1,3,3⟩ ⟨3,4,4⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs344F.fits Hubs424F.fits Hubs133N.sound Hubs344F.sound Hubs424F.sound true 1 Joint.F3018.selected Joint.F3018.complete

end Seven.GateStar.Bank
