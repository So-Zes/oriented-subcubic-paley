module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs203FSound
public import Draft.Core.GateRowsData.Hubs315FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1286

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs203F.chart Hubs315F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x199bb8f255, 0x175a34520c, 0x1759e04611, 0x199c216079,
   0x175a444611, 0x1964650054, 0x17d3291c4a, 0x185bc0521c,
   0x1831e4a83c, 0x1893d99e79, 0x19ec8a321c, 0x185bc5b622]

def area0 : Nat := 0x1f3854e852e582942c049142c58a122048a122e50b952e58b172854a852c582942e54b142c7ce153a10a940250a850a08b8d2a7ce96225861c2e309112c7ce153a14b860a50a950850a1200408000000b9422542960678fbf3c5b3963e5df1f2dd8b9f2ebc716ee589064408b66247cfbf3e5bb962e59b972dd8b1f2cfcf96cc486973e74b12267cb8f3a5a9963c59f1e2d9891e3cdc716ee582942a5421428049820048913181d78e0c9c2

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x19ccadce8d, 0x1963a90664, 0x1a6cbe4447, 0x1a6a18f811,
   0x175a38380c, 0x1993b9c655, 0x19646dd28d, 0x17d3b9c440,
   0x1a03c4440e, 0x179264ee6b, 0x163a30ce45, 0x1a6cbe440e]

def area1 : Nat := 0xd42c0e3d7af4ca562c16207ae52b160b103d60958ac68d1ebd4ac582d52f5ea160016a95a350b018f5ebd328d8135681d9000c0020400068562816a91aa50b020a10393a058005aa468d4a8561d3af580562812200a978056384a1460000000000001e2868d000802f34bcf9b42ec69a1e7cd0030b402f1a250a14428002000810f3434f9a04606801e3400000ac02104250a3042800000080290084009428570a14380020400d003468018

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a6cbe10b2, 0x1a44be1054, 0x17c200a84e, 0x177258ea40,
   0x17d338f206, 0x17c230aa4a, 0x1a6a344c0c, 0x19fae51a70,
   0x163a44a640, 0x17d3a55c4a, 0x195bb8e840, 0x1a3ccdd677]

def area2 : Nat := 0xfd6964f73ef4e891a4029d3a5f1a0a15c9a507ed4d9e42dc9c80020542870b9b1a4009b3a4fda0b3c85a91a000100a50e933624800046480912650087256000a1548051ecd2900e7de9092024f010a43eb4b2799b5a08931a5cf9f004498d367cf88224c69f3e7c401003428f1e000801a3478f106cd0d1a7cf8800006891a3441b3614b9334008930048912000000d003468000006891a344112600d9324200801a3478f106cd050a4cd00

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x17d3b92a47, 0x1952350e07, 0x17d344f24a, 0x1a6d010c11,
   0x1a69f04611, 0x1921549411, 0x1943b9d611, 0x18a3e1d246,
   0x1952591c54, 0x1963d9d677, 0x1833c9787c]

def area3 : Nat := 0x200189040051f3612f9a3460d9b040011a1478d85be68d183668101046851e361228034002810d14100147cd86be68d1a3c6c245006800500122800000d9a000401a000000002000000004188040050000044000000000000000000000008000081000004000040803c62f1a026c01e3178d013600f183c68002000000000000003c60f1a0068000000000000000000000000000000000000000000000000000001000010200f18bc68083

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨2,0,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨2,0,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1286

namespace Seven.GateStar.Bank

theorem r011203315 : AllLabels ⟨0,1,1⟩ ⟨2,0,3⟩ ⟨3,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs203F.fits Hubs315F.fits Hubs011N.sound Hubs203F.sound Hubs315F.sound true 0 Joint.F1286.selected Joint.F1286.complete

end Seven.GateStar.Bank
