module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs321FSound
public import Draft.Core.GateRowsData.Hubs403FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1635

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs403F.chart Hubs321F.chart
abbrev Covered := Masks.Cover ⟨98,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19a2804e17, 0x1a54e4d04b, 0x1a651204a6, 0x1863bd0c6d,
   0x169b04ac1b, 0x1502205821, 0x188974461b, 0x18a431928f,
   0x188c00c012, 0x14d210581b, 0x1a52d0f65c, 0x176b054034]

def area0 : Nat := 0x16d3adbe31badf0003adbfffadb7dfff90fef7d8c6f6ffffe16d1251f7ffef7631b7fd63185b4cf7f5bdef7e29acd77fff00033dfe73f9cfeb7b39f8a6adb7cb6edb6f9ceebbffff5bd16d37fffff7ffe631bbfffffbdf7a008b68ffdc000fdbfb6db08fa5badaba53f19fb7bedfc00016d28026110000adabffeb08d251adabe77f19ff7be537df70002802ffdfc676de7ffe00000002da3e77f19ef6b77d1df49ef8b689ef98442da0000

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x188b24da1b, 0x19cc85be27, 0x176abd5c2c, 0x18d409ae7b,
   0x186284fa6d, 0x18a1802c14, 0x1803b4581d, 0x184b04ae3e,
   0x189b40f668, 0x16fb5ca027, 0x1a51ecbe4f, 0x18640cda2f]

def area1 : Nat := 0x63180000001de618445e47b5c0008026c2380244201692d23000200900020090000000b08c000802400097b400013900c40000000b08c4e400004200310000802400093b40001390000631b9cf0003def10805e4679853400000001dd00009ffae730003009c027129882b779bdec000ce3c0009de4000deffbee00038cff0afedf1844770b9ed8c6882c000c6b620a9ffffff0003acf00039ef882b7bfeb398c66718000f7fe20adefc731

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a2bdd8012, 0x189ba1be27, 0x1863ed9224, 0x137980a016,
   0x16ba20de2c, 0x14d2185821, 0x186405a689, 0x16fa78b834,
   0x14b93c9626, 0x15212c4e06, 0x189c098ea6, 0x1a7c092e1d]

def area2 : Nat := 0x21080000000f384845a6379cf9df0002803d6f49280da2dfbc43461014807b02ce00002ce084229805201cc00004415df7000021000006100840a6079c484208407681cc02100da0a52e77ca601da0db864a5b6b7daf10d0002803c43400000000000240000000379d00011051a4319d000000002428030002893c434000000310d000000000000000000000184000000000000000000441461000000004654090000000002400000003907

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1a69a09e46, 0x1a6c44f268, 0x1a2c090c5d, 0x18a43182a0,
   0x1a23093488, 0x1a14e4be16, 0x16d305484f, 0x189b759288,
   0x1a5520da5d, 0x16d290da4f]

def area3 : Nat := 0x300c88600018c600018c6025800063580006318000467409404118c600018c600019c60410086025800000000002418096443408400008020000906041018602400000000000065010402180860001cc700018c60241d0f021194d321cc034434084743c8d86534000000119d2361d0f000110d300cc034434084320c8ca4434c03300d19d0209d0f233194d021000046748de02080866534000000110d02180860218848021000000008cc

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨4,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨4,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1635

namespace Seven.GateStar.Bank

theorem r012403321 : AllLabels ⟨0,1,2⟩ ⟨4,0,3⟩ ⟨3,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs403F.fits Hubs321F.fits Hubs012N.sound Hubs403F.sound Hubs321F.sound false 2 Joint.F1635.selected Joint.F1635.complete

end Seven.GateStar.Bank
