module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs014FSound
public import Draft.Core.GateRowsData.Hubs150FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F581

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs014F.chart Hubs150F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab374ec1c, 0x1ab4120455, 0x171aad0e0e, 0x197200e45c,
   0x1ab288f239, 0x1a2475e472, 0x1722ac9407, 0x1ab2c8c806,
   0x18ea58720c, 0x1ab3906e07, 0x18eac54c79, 0x2e43b198aa08]

def area0 : Nat := 0x7ff682b1487bd7b6ffef9fdb69cfc94e800bff6a69d5b7bff4e56aab49039cff5afcffff7e80263198489ae4000dd779af6eba8ab44239cff7bfeffed369cf631b848fff6a69c67e9ef5fd6e9b5d85beff7d7eff7fec0006b99848fffc6125dd5fff7ff4e9b4903b7d0003efbfbec000c9ce8007beee7b5d55fff5fd6e325d87bfd96fb653ddf6802c9cc0005fd6612ddf7bfd6ef8e9b4423987e61deffab6a9cf421a8007ffea69467efff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1ab4047c0e, 0x34689bc9d000, 0x1ab2acb855, 0x14b148840d,
   0x152239043b, 0x31d73379260e, 0x14a9c88e00, 0x17d3904e13,
   0x1ab3e9c822, 0x16b1e46408, 0x1842ac6403, 0x18b1c0aa00]

def area1 : Nat := 0x601a7ba1047cfa44131c6ffba76bc30b8ce4590000fdfc0006a7ea9a124fcfa4413bc76318000c30b8ce4590a0173d8abb34a0c000000c23300c10524a0000041492834bc0003080c20709a68b9de7ffa0003ce3ffba208cfab8ceb08c600fdfc0003eeefbb8feaff3b08ef27bcaa7fbadbe9bfb4bce01bfecebb34a2f2a0da0f63300c105bcaa76b0db492834bc600bdacc2000026928daabf2a0829051ca2092adbe8b704006001da4000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1ab4752c1b, 0x1ab234720e, 0x1791909c10, 0x1a43c8ca03,
   0x1812c8f21f, 0x167a910027, 0x1391946c07, 0x2f2390ec6620,
   0xc7590b2, 0xb58721c, 0xb912c23, 0x199aa8e44e]

def area2 : Nat := 0x4fd0000cc2d9f51693269affb19d0690860dfb630ccf780007fdee9bdf773ec739708d66d34d9dfb5800f2bc0004fd3cef308cc030001949708402061c80004081860709c0000001d2f4312218d1070cc12900000253441c02400012900004352008398cc0300000217085241ec300000001800799e30c0d20c232fe0000ce74be52483a6dafff0990f90961c926b4d6fb00002ff0000ce7dbfd2490a442ff610c4f909210410a45efb910d

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1ab33ce445, 0x1962ace411, 0x155a1c760e, 0x18eb94b807,
   0x18ea90ea1c, 0x1809c8aa2e, 0x1521e80e00, 0x18b3c93008,
   0x1813e90e4f, 0x2e5629e47210]

def area3 : Nat := 0x1fc2efb0002af78422cb9ffbe8820003b7f92eee330002efa440296a4202803f5e5491f5f69684203d7f534c00044028225d62ffb8406bffa5a0d20ffbebff0003b7f1002e334d22f7a1bc0e9b00009cc0002db9b39c882000000092eee3300006d81d627598406b720000c20bdae35d0002a721002e330d227584422b7ac606b73f5e5491fdf6b7d4203f7f534c0004d2292a56c09ca0000ce425a249977989ea108596992ec0004400088

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,1,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,1,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F581

namespace Seven.GateStar.Bank

theorem r002014150 : AllLabels ⟨0,0,2⟩ ⟨0,1,4⟩ ⟨1,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs014F.fits Hubs150F.fits Hubs002N.sound Hubs014F.sound Hubs150F.sound true 1 Joint.F581.selected Joint.F581.complete

end Seven.GateStar.Bank
