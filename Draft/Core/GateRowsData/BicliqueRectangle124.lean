module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs042FSound
public import Draft.Core.GateRowsData.Hubs450FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F124

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs042F.chart Hubs450F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x117394de17, 0x104530de17, 0x11ea79ae17, 0x10d308a024,
   0x102308a024, 0x102b5cde17, 0x132b08a024, 0x1031bca024,
   0x11b441ae2e, 0x11b27a8a17, 0x1513251217, 0x1580d1b42e]

def area0 : Nat := 0x562c559116eda1108328dc988000114e45b36c529562c00354afdfaf1e3bfad0093688d320183002400813bc8a4ff324635ef550b60014895af44801dfd69f5dbc568b3a44804ba1069409c451017cdb814ab238c9fbdfbd56747bf7226ca173474ff60277bf1ef9f54b57af481d63dffffef5ebe2a20e1736f17b7df1f901affffab7fffcbfdfdfd1cafa747b1feffff5155f9f7d77f1f7afed9b4c5fd1d9fff3c5646fff7f250ad5f277e

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x10d994ba24, 0x101941ae2e, 0x11b44d4c24, 0x100d14de17,
   0x1193f1ca17, 0x11a284de17, 0x132b068a17, 0x11e1a14224,
   0x11aa268417, 0x116d30de17, 0x116a98de17, 0x11a5411217]

def area1 : Nat := 0xf403d7891e876beb422ef899fdf1eee7d3e6ea00208021004f7e6cfaf5ebde742cb5a774bc000000000001ff8f5f3ebf73fec7d31f4c9fdaf3efc00f5ef3a175ed57e1bac037539c02ff7c3d6951ebfa8d0ea26889dbca161e7c68a18fbe28b9e26766cd83364c59d9832248080131f1e4c3963673d18077ffd07068c03100059ffe7ebdf2ffcfbf360cf9736f6f8ebf3031b39a8fcfbf5e69eb4588c7f009e9e341c6c79e7a38729882676

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x101515ae2e, 0x102408a024, 0x1499d8a024, 0x1068462036,
   0x109a222036, 0x108a21be36, 0x146a0d4c24, 0x1319754224,
   0x1084a5ca17, 0x11e394de17, 0x14f1d8a024, 0x108934de17]

def area2 : Nat := 0x6420c001024da04400020008ac78c1a2878e1e3464d1f1420002040a0028530d1c0000191012a342000975e990075e1c72f7e316868f1cf850f1c581468008f04800cb4c1170008006464a8468a1e7df800cb03c81d8bc9be4eea93f0e0d22746113020400002400714bb51e4409402850b802e1d5e1532776417e6a5589f8256f7633d7fdbedfda5a60f2e45b5f6ff59d451f8fbce53bb20ff7cecc9fd0edf889110eefd1b3e2d367f7517

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x105b48a024, 0x11ca79ca17, 0x123abdae2e, 0x138a88762e,
   0x1661d8a024, 0x1203ec762e, 0x129a60ec24, 0x11944cec24,
   0x105b68e836, 0x10f0d8ec24, 0x105a25b436, 0x11b394de17]

def area3 : Nat := 0xd306c4d9b76ae98a836edd93f2c10183660c9e542dc8b16250124d1f303ef8c997260c18438a5c3e72eccbbeec4fff326fcbf76c8d89129953ffe8c5ffc66db97ce4dabe6239dbb7675c106c68dbf72698aeb6ed99fc041b1a2c793a20020422504200012210a9001950b400c5894049b56cc0b366400d3030e011306049012448b7213d98938ecb510016bc1a664ffb2305bb0107efb30b4e990035cad4024041b184efd532003a513165e

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x102298762e, 0x14b1d8a024, 0x119281ca17, 0x1041f66836,
   0x13c8b26836, 0x11a89d4250, 0x109a222636, 0x10127a2665,
   0x100c4e6a36, 0x1042222036, 0x1100462036, 0x133ae9ca17]

def area4 : Nat := 0xc0406402992a00b168d5c307a0100002c1801df067c9993210000000000007e01eed7afc5c000000000001bbc66ffebf67e641100fce90f6f9fee62387e200bd4c864afd807335f8c37c040200b8f2062316ba34cd7aff3b7fef7cff6fdfaff2f9ffa7140458f1a3fbf7bf5bef5eefe99466c580bec0f5b4e581b0000000000007be3abef8f7df9c7890ff5853ffeefba86e4f9f8eddfb5e2ffb05f6f7fa75f9d7139ebffdf6f5daf3f337f

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x11bd28de17, 0x100cd63c50, 0x163b068a17, 0x10235e8a24,
   0x135298762e, 0x11db94de17, 0x11b284762e, 0x101925ae2e,
   0x1760d0de17, 0x131a88762e, 0x117134de17, 0x11ed08ec24]

def area5 : Nat := 0x480038640a055822e3c58f3e5ed87bf5ca4306c003170000ad53340acd8500102030004dab3c64e2b579d5c6efc7363fffff41fcfd090d2bb8805e6e2bf1d5c1ef96a111cb9fe175d79c869fbff78051ea214ddfbe35304547962810628b8e063fb77641dbf72d5eb952b4e855009f4e756333df3d54fcf137831494183160f53b9ecfaef97fffd59ff7b6a53cfffa03d9deb9d62f57968f5c79e27b818ecf771862fdcbb1affebf227f

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x1011a5ae2e, 0x102348a024, 0x11cbf1ca17, 0x144b254224,
   0x11a2691217, 0x12dccdca17, 0x117221ae17, 0x1192e8de17,
   0x122530de17, 0x11232a8a17, 0x106225b436, 0x110368e836]

def area6 : Nat := 0xcfa75e5d9ff78895626489d3b56cc53b76ecda2668ddb042cd7be47fa5fa6ed89a266d9994548b12005811ab278fffbf6fd73254edd3974a95afe49f7b72ca959e57e9fb616a89a40e3d5a7dca99ff76c992b7ec9ffd5a024a543b76000000000000d682953f1efd80000000000000a140a5428138f9f2e7cb1738644911010c9a34283db8c18fdb1e5cdc3972058f0420008046cd87b75a2de0e0c006000ca5a0258407bf6a305200a007a

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x131b48a024, 0x150934de17, 0x13c0f68417, 0x11a9a5ae2e,
   0x132b0a8a17, 0x1280da042e, 0x1379954c24, 0x1193069817,
   0x14f394de17, 0x1121958417, 0x1193063c17, 0x122a84762e]

def area7 : Nat := 0xed22940112a920f48276acd987004c1372685d046cdcd133ca12004000008008980004089117ab41112e75f9d26fdeb776fceb100fcf9e74f4fbf345cf2a4c25381069483f689cbb366fdea944ddfa97490eb7749df80030000e083b0e8d20b24112f3d68d1f9f7e910a040840c1b7c7ec9fbdf7ea4100572bda8060c10900244ffa3d97fbb6efdf7036f7fff70c3f35a13fb75a0c8a3a5754ab07c80d904828f32144a7dfb2007201f037e

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

def hubs8 : List Nat :=
  [0x13b3edca17, 0x122b2a8417, 0x1195411217, 0x201108d0ec24,
   0x14d3c91217, 0x2030a324762e, 0x20206195ca17, 0x14b1d0a024,
   0x103b24a024, 0x1378b28436, 0x132c0c4e50, 0x1179f66836]

def area8 : Nat := 0x191914891eea8a3830bf70c7f579d5ab5ead7ffe7ff9dbf7fdfe497ef5fffaa75bfdee5cfe1004400022c5bbee2fffbfffefffd43fffb7fffbfcf62ffff7e47feef7effb3f6f3ffc377d5df1683fff1bef833976f5f804b3102459120001a012001200000000000000000000000020c10000053260048a1600009000000000000020000000a64c008150c000032e58a0002d93002cc0234244801028000002000b0100051020001a0120052

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x179878e836, 0x10b368e836, 0x1541a5ae2e, 0x14d348a024,
   0x105b98e836, 0x14f4d62036, 0x132a9a3c50, 0x100ab26a36,
   0x11dc50ec24, 0x10d35e8a24, 0x10f329125d, 0x1348b26836]

def area9 : Nat := 0xe9064c78b0a85bbb2efdd9f7ead1213ae5e8dffdbafbf5dff120000900a804945ae2cc01afa04e17be06e9feef4ff7774febf9dcefa61f7fb1fff7c476ffffb7fef2ef7fe27bbff637fff4406fbbfe4bfffefff5dffe6c18a77e65ab102c51a3024d000028000000372a8c0a66204000000000001362d73b7eb55e2952b56000aff2b5ccc4ac5fb95ce1773d0bdeac50a1c8059bd629d99d2af50bd5ebf3f170950ac584523102d73a753df

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

def hubs10 : List Nat :=
  [0x108441ae2e, 0x110308a024, 0x16589e2265, 0x17086e6836,
   0x162284de17, 0x100d462636, 0x1288123c50, 0x11ca81ca17,
   0x106a98762e]

def area10 : Nat := 0x6519f728c0832c347062800a801a2468d002402302851800201101008c0010c0070e180050000000000000f80167c227062178f5abc0001898f984214780027cca1020cb0d7e1ca0036c578b7a8d3ab240cfa3000028029100043c0364d18362cc5b160400106201df61b327bfd7c859933005e9f2e50a31ec00b9b3640b966e799b322e8bbf3edc91403da21755ccd5900d4d932edd9b172dcf8520deb102cdad112c5ff8f61c2ec0aff5f

theorem checked10 : Covered area10 :=
  Masks.Cover.packed hubs10 (by decide +kernel)

theorem complete : Covered (mask 1372) := by
  have covers : (((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| (area6 ||| area7)) ||| (area8 ||| (area9 ||| area10)))) = mask 1372 := by decide +kernel
  exact covers ▸ (((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join (checked6.join checked7)).join (checked8.join (checked9.join checked10))))

end Seven.GateStar.Joint.F124

namespace Seven.GateStar.Bank

theorem r001042450 : AllLabels ⟨0,0,1⟩ ⟨0,4,2⟩ ⟨4,5,0⟩ :=
  Masks.labels Hubs001N.fits Hubs042F.fits Hubs450F.fits Hubs001N.sound Hubs042F.sound Hubs450F.sound Joint.F124.complete.read

end Seven.GateStar.Bank
