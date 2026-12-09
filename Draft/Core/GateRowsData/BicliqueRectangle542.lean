module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs450FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F542

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs450F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19d459e49d, 0x2ac439705017, 0x2f26b2907a2a, 0x31c55138541b,
   0x316601446c02, 0x33a809e86417, 0x31e6ea98ec32, 0x3518d3545017,
   0x2e6541cc4002, 0x5b4c8428ec7235, 0x34864274b224, 0x301641d8a001]

def area0 : Nat := 0x3b7c7885fbc6ff513e3002231777fe0118341fcb84de00000bf68d72fe05d9ffe0000035b479a02094002d3ad4f8c028896ff842546074b6746bb34a3e8e1d1aa0c0bda7df0f0810e8c7c78d966e8c5153a346a72235a1b5e69db3001804d8c3e6805dfffe3c6b407f2e7f780ff66f9a03cffe13202602000006dbe68782006cb5eb52e3038227aff169d1b1d3fcd11ecdfd9138695bb762449e3c3c30f3a11f1e7e79dbf0454faf16efbd9

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3016eb3d485c, 0x3167a290c82e, 0x354549ac5e23, 0x348510e84c20,
   0x32a809045e2a, 0x31e712751404, 0x34483a906c23, 0x5b2c93b1c8ba32,
   0x340602fcc820, 0x314653217c6f, 0x34480aa11274, 0x3478e2a92418]

def area1 : Nat := 0x6c01200600018776349010e0a757a45aede03bcb1603a800048d6901e09eab835f8dffbb05d900000b5103068d52547b40d14ab56ff4302e6a399bacf41b1be84edfd82e1dac3636e063c58b17295352e7ed8933dc03a167d40004007800074400008c00042000000000000000001ab400000449ff80feeff80006851a3400f048d22144000033300e90a4005af1abd6a21a02ec51f7229107bc32b949c3001a14c800004127810e64400

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x31a561c47a18, 0x1a7c2190ab, 0x2e5559908a04, 0x3528cb584c15,
   0x3167c398742a, 0x33a924050055, 0x35554274d604, 0x2f0642c10a3b,
   0x35372aa4c851, 0x315731d47415, 0x34d72b5cc83b, 0x1522389c00]

def area2 : Nat := 0x3eec03354e8100a824b823e00068119858000ebfe1ffff9ca0008880054600010ac003010000000ed500008204b050a9c055bd0e7ce8353c3d45d02a620f3a36e41ba28f2e092a22a484cb81ee440810266259a3a60efbb1a0001a9720800b300c00800008800027c40002b800044c80040001b00e40380001200ef4c057c35cd4b041b0c00309682439102083d0b80ac05910beec6b44269014a052344884abe3031f0821e6480d026080b

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x353561c8b80c, 0x35387184a002, 0x2fa4e9e44600, 0x348963586415,
   0x356a443de401, 0x1ab3ad4832, 0x33a7221ca640, 0x34b6ba806c32,
   0x30070a905e10, 0x31671290d42e, 0x3016b1ac9215, 0x34f4e9a8ca04]

def area3 : Nat := 0x36787814000f91aa26380a202100000118000c40a000028a3b38c002016e82d0290000005400015100000147cc89c028c8cc8312046913b34600110a7c0c98000000932f0a8c880003d14685044008d9b3a34180a27c009000c000035a7df9e0234f1ef8606fecc63444028d3a346907006bcd900b402dfe10037ac023460102b5fbf3a759bf39a2209931e28c51304a8c28549e287cf00004d63f7eb1c817e31add997b344501d7ee0c881

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x3518f3910e11, 0x347449887604, 0x3484ea0cde04, 0x2d756ab10e5c,
   0x33586b995802, 0x2e6429cc6c15, 0x3518d375062d, 0x351a343cec39,
   0x5cae463224c85b, 0x6a7163d1d83402, 0x5cea3491d89c38]

def area4 : Nat := 0x200003b76104ff1a03fe60004208001d00000600004a01480000000000000240002468000000000cc0e033180008f100001800040500303c0402905926180000e9d84d1f0600bd9960028680176208c39020018200040005600023001c6889e00480086800640e05001403afcefdd080000000100fdd0091e6d50001938000753a42402300bb22e3a000347be0d0923af5bbd140015a8760f4143c22751bc30a1a4e59b2f448c0a20a65181

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨4,5,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨4,5,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F542

namespace Seven.GateStar.Bank

theorem r001450141 : AllLabels ⟨0,0,1⟩ ⟨4,5,0⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs450F.fits Hubs141F.fits Hubs001N.sound Hubs450F.sound Hubs141F.sound true 1 Joint.F542.selected Joint.F542.complete

end Seven.GateStar.Bank
