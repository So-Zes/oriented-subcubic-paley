module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs144FSound
public import Draft.Core.GateRowsData.Hubs150FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F414

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs150F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2e364228c861, 0x3568ebf5c818, 0x2fa559c86000, 0x33a7eb919e1a,
   0x348922b10e18, 0x2d6359384617, 0x33a8b3c86202, 0x32c8e8e43000,
   0x356722585000, 0x31987b75a830, 0x2e461aacf239, 0x33a7519ca232]

def area0 : Nat := 0xef9f10283d77a87e85d9a5c858e91a75d0f432f3c6bd604ebf69918347de3528d1b7d3a62d4f97ae77dbfec5621060a7a10400059e62d5e9dffc0207c03dd2465e3d3dfefff6f7fe50a01a447dfdff4000002f8600000400002e81ffecd05013844b557c0af6e6ff80040236e7dac08c016dff7268cd002f7e982c060080f3674801804196976c17f00bff936e0000001fd483060089f8fef1fb341407f112f45a22034b9d600100bf3806b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3568eaad4647, 0x3464ea00e429, 0x315519cc722a, 0x3396e2b50e37,
   0x3567eb585e17, 0x30e61a58c813, 0x1ab3509228, 0x31580ab8d662,
   0x3467d0e44018, 0x34f721a8c818, 0x3556b26c7600, 0x3483a8e43011]

def area1 : Nat := 0xd002446900000674ac02065f801e5438000440bf5d9d8466ad46d1a240b9790bf8a300c42e46af52944edc19580149003f217014e000056a77745689daf40000024001403f7b900310addebd00c203d0245cc021fdfff0001f753e7200f02000091068f9ed100f4000b428040112be800181180f4cc8d100cfc9bfa00fc85e6b4803c080000003f9022000fd97f0d8ad1a007bd600000d600500006c0002461bb64df5181723c0000001780

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x34a6e9b8c259, 0x1ab3711420, 0x1a34753610, 0x333722ac7231,
   0x34e963217c1f, 0x3016e1c87a30, 0x2fd722a85002, 0x3524b1445003,
   0x348439a88018, 0x3568e274c402, 0x2dc502286404, 0x31464228c202]

def area2 : Nat := 0xb9aa44f30016db340123b000040d1a006881b323069dbc2c60005f805f20003200007702027815f27580f02008d00a0000bffc000f814064009a4a70110040b800608016c80001fc0001801ffd48004d8840001a0001168911a0444e240237eec1181a347805a2025f0136b040a138817e8d7c816c4013ff9ec813400045dd4519802751ab0401e803f58285004c00083028a3d702f845e215890000febba00000011804400000510044018

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x316622ad3689, 0x19b3f49230, 0x2dc3a990c232, 0x3559d359889b,
   0x30b793710e30, 0x31a6430d1439, 0x2f5792ad1461, 0x2fa6a2a46005,
   0x31655a8c6210, 0x3396e190c201, 0x3367c0f04c00, 0x1a33d47218]

def area3 : Nat := 0x98b048c140121a748c02f760258f32380330117e08198210088069ce4740044a26600ab6034c0d000448d0000b3008f980005cc8c0048054fb027e08402679b3384104913f188002541123040e000000d7f2460fa600077a2028fd48000182828000010ff8c1f6c00001be7000000001373835000028990002880002c6800068000036e70fb2000032200052000000000000000146c80bb7400012340001000001ba038db4001ffe2818900

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x18eb113682, 0x19f4754651, 0x3368eaac9231, 0x31651900722d,
   0x2fd6b2c87415, 0x2dd5f984aa28, 0x34d451e4b818, 0x316639a8c84c,
   0x31d7a1847218, 0x2a043994a228, 0x3396eb28d418, 0x3146a1706c30]

def area4 : Nat := 0x68011088269fb6000000020d109a0034000608400012000000001180460005b85cc051a32d6e0802045bd4a0d0000000380000000000005101000009600000460208001ef06900368ff1800008000001100004802001a80440238014004a301cd198c60404dac00000debe38d9f9cbaf471d7ab85f66f3cd4d3ec00a0042000b4575bcfa775601d00ff266af00037bdac367e7fb391809f9c000d9af36f4fb1100000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,5,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,5,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F414

namespace Seven.GateStar.Bank

theorem r001150144 : AllLabels ⟨0,0,1⟩ ⟨1,5,0⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs150F.fits Hubs144F.fits Hubs001N.sound Hubs150F.sound Hubs144F.sound true 1 Joint.F414.selected Joint.F414.complete

end Seven.GateStar.Bank
