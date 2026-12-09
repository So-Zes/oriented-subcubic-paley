module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs154FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F343

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs154F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x610eb642389c07, 0x659246eae54880, 0x5e4ae41990aa11, 0xc71c895228c8500c,
   0x62ceb4e9908e1c, 0x58e6e339288029, 0x6971b843d9e253, 0xc6610ee632ac4420,
   0x5a8be281285003, 0x5e4e9419a8b411, 0x6751675a38640e, 0x65f2c8dc21605b]

def area0 : Nat := 0x11d252a946414c108e403956e53d0028443108c522040040114d04320420108823c59b050442c0228000926c52b04c041b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x654d55f2001801, 0x68f196729d1c47, 0x52a8a251004404, 0x69f0e51a04b80c,
   0x659076e2c90a30, 0x68eee75aa52c45, 0x6ab3383b65602a, 0x682fd6ab0d0655,
   0x61ce451994b80c, 0xcba1ca34414c340c, 0xc39c8a32e0e4440c, 0x68316792e4c840]

def area1 : Nat := 0x768000440100004200000000000048000000011f944641ca00c208b124c19e04140020308187006018f000008010441ae

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x5d2cf3394c6e2d, 0x6a52c7fa0ca847, 0x68ec65118c8c11, 0x6750079255144d,
   0x68eeb703394e8c, 0x68d0f68af90e11, 0x596a73c8d44e0c, 0xce9e4a33c9341807,
   0xd1a2cf234954220e, 0xbf5a49d3c954441c, 0xca9a48e3898caa0a, 0x6752467ae4f232]

def area2 : Nat := 0x13102b0826848f02123ca0000092962c22a0a3000002386870300832004004400904230020000108400000880000310842

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6670671234b401, 0x696f66794c2202, 0x648c7439288022, 0x655166e288d255,
   0x688f669274f261, 0x62aa95196c480c, 0x654d2582390a0c, 0x68cbe371909411,
   0x696fd6ab211a22, 0x69ae96aaf8a61a, 0x6831674af82205, 0x674c85c234480c]

def area3 : Nat := 0x801501100000080000000022c000000008a00000001047015114c0000651005101a417100411406c4004155e0030048000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x6811c792548022, 0x68d074aa288c22, 0x6551c6aa75065c, 0xc212a6a2e0b44404,
   0xc658c8e228881c00, 0xca9a8b2438a41802, 0xcea1ec85e274b82d]

def area4 : Nat := 0x1040000000000000000001000000100149000000000000120120104041c40100000004000000040100000208024400

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F343

namespace Seven.GateStar.Bank

theorem r001140154 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨1,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs154F.fits Hubs001N.sound Hubs140F.sound Hubs154F.sound true 1 Joint.F343.selected Joint.F343.complete

end Seven.GateStar.Bank
