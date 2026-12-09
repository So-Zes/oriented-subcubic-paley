module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs045FSound
public import Draft.Core.GateRowsData.Hubs123FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F143

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs045F.chart Hubs123F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x17cb115c70, 0x186b8cf83e, 0x18da50b60a, 0x190388c206,
   0x17b3c03614, 0x1a33388a03, 0x1862e0c00c, 0x17b338f824,
   0x17c3110646, 0x1aa26ce20a, 0x1a32f8f83c, 0x1a946c8c18]

def area0 : Nat := 0x126c79a3e3c0339f3e17fb3bfdff169f5dad4ac12300ad9a3b7660800164014ff3d1bbb6b5d5a0003d1ac5efde987eedebf7fc6a357ed6bbb420133a7a3dff9eedfdf5af8f8f05fceef7768582d46b53bbfbc17fb3bc4805e017a70002c8d267eede04023e847ab500f5a002367e845af7ad5e9f40346800000681c01fcf5f7eb40b3a7d13f7f8368dfa91ebd423d7b92afdfa16237ea5fb7503113c2df3e3868adf3b7ef9c36d2f02bcddf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x17b3c54640, 0x17ca68ee27, 0x1518f05205, 0x1994a95203,
   0x19b465c414, 0x19ec19b822, 0x19d350f85a, 0x1a9419ec06,
   0x13c160420c, 0x17ea0c8a06, 0x191af16a13, 0x16e1d4b63e]

def area1 : Nat := 0x4bc6af5e01e80017401f9a001230a8d18900006ff028c02d906807bb463c80d1b000001b020adf841917b0055dc7cc6e80dbf7e3664768811fd4db32f413a1beef81f21046dd1fe8ac06bc7af5e05c825efd3a346b7b1a5f1df91ff1dfff00408375e3c6e6471f780684edab0371900000000080b166ff6237ff00690df1cfc16a7562b92a3ed22cc7ed5ecfec9d73b16de58e87b7d11b477c55bfef8e5f9d19f1b993b3d514cbd8e0c8e9

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x18338d706e, 0x1953f59e7c, 0x19a3b92816, 0x19fb70e203,
   0x1951e04c0a, 0x1a6a34400c, 0x17cb9cc20c, 0x187389465a,
   0x1a31c43403, 0x17eb885a06, 0x191469703c, 0x1781604414]

def area2 : Nat := 0x560000046015cd093468000037e0cd3b180c600080548d4c5460c03942c300d5a3468011b400100080018bbc646dc8d0eb5ea560e46237e80329ca1639768c1a77400d1b42cd1a800edd702102e6071af08357a313ad69550255be7db4c0001b407ed580062d70b73e3605022f9f01da378f9c8f4f1c8000d787cdcfc062c5fbeebb023969bffbf9f13011fcfef7d5166cff7958756e8d1fbffc4e8307d7df108b070f7bedeb4c89568c63c

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x195465a88d, 0x1a94352a0c, 0x1aab812831, 0x1a23e08c2f,
   0x16ca0c7814, 0x1a3be55441, 0x1a3338f006, 0x1a3489707c,
   0x1a5bf5e271, 0x1953c56a79, 0x1839dc7828, 0x1992dd1411]

def area3 : Nat := 0x42803a5e25146031ebc3a744200011b30000900678b08000be6a7cd176d11f003cf80360c00000f550a017c04f9f1e8c07e212464e6d024351ee8bf3c8f881efdd1b441c087af0c1830c2820f4629106051fbe3a3cf200080308080000800000f82ce03700c72b5b5005107101d40010200053fbb80008002578fb03f0000b806601bc00087f9b2089038cafaf40944002df5d850680014befc21fa0005cab1c044031ee9e9c8840185ef7

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x163a0cf45a, 0x1672848c21, 0x195280f80c, 0x1993d9e45a,
   0x183254f855, 0x2f66a2d4c229]

def area4 : Nat := 0x8000440000104040a2000000000000000000000000000000000000000000000000000c800000c5900000000042c8030000001020018000000830000000200011004400d001208000000002164000000400022000804e251a30000000108d48000000634707b009b340c2003400013024918404d3f118d9de00000000000000902716383b801857a91a3f80244900048880069dc81604d0118bc423762000c56151a310067ef0b8d988

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,5⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F143

namespace Seven.GateStar.Bank

theorem r001045123 : AllLabels ⟨0,0,1⟩ ⟨0,4,5⟩ ⟨1,2,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs045F.fits Hubs123F.fits Hubs001N.sound Hubs045F.sound Hubs123F.sound true 2 Joint.F143.selected Joint.F143.complete

end Seven.GateStar.Bank
