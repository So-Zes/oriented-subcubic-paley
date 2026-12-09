module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs402FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1865

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs402F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2e53b1c47c16, 0x354702b45214, 0x3528aa148c3e, 0x2ec491689220,
   0x33e92aecec75, 0x19b3b18608, 0x32e7a2ecfa78, 0x31c719f47830,
   0x1aac6d5c74, 0x35471164280d, 0x3268f351548c, 0x3057a2ec7014]

def area0 : Nat := 0xe1d7855ebc783323c78d1e6d58b440c50202a858d06bc7863664f993268d8936787b8302cd9b007cd020024da71e29d1b566c0037e6459f363c31b3e0069f3e7c588343c18f1efc080107d19f7eec00336fc0af5e3cd1a5e09fbf180800f1634f82542910114081aa143402f1e2451a1e0059b064498f045ce873e6c69f3e7c19920bc48a6e0dd9a1a09593247cd0f3a2cd83086c78a162078e0e7c73f3a14f9e5e7dfbb060852f00bdf8b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x35238930420f, 0x2ae4d9ccb248, 0x1aac715c70, 0x34e719d8780a,
   0x18e389223b, 0x346929e87814, 0x310762652a38, 0x2aa469b84006,
   0x336902a4781e, 0x1a74549210, 0x3388dbd07a0d, 0x32668a98e820]

def area1 : Nat := 0x166a18910001881e3c69f1e361cb872ed0b87060c387641c38768002000010e142c78f040ef5a941a19a012e440bd6a746b76e143944e1dbb42609934285de123c40216125c71f3c681057e1c7b4241003f2678d072400186040110024487026c580462d38af6bf7c1818c07b460c08100a4005d21840a1c00000ad4e186864000b131f53b9baf1c8c403584d7668a18265f82022442f104f405139d7ef5fb8943ce1bdbf44a04eb00bd1e9

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x354a23b06008, 0x3157a2ec9038, 0x3255526d0a71, 0x2d454a612420,
   0x1712ec702e, 0x1aab88ec49, 0x2ea548f0280b, 0x35573270f41f,
   0x2e2621c0dc49, 0x32a70248a648, 0x305701683c18, 0x31c712443c0a]

def area2 : Nat := 0x4203daa0294d090046091cf6400000000000002443c74488910214801294089012c040022001206e9d51b40044982471d1512a522c08040031865c16e0440af2a81241024977438529a434b58a97869290106091426508af6c8da7b4000418205280400000800a000085cf9d1024850844c8824b4a4cc30321c09346000a0060420010bc80c30105b844f8382468c728745eca14235b32492d80019d5f15a218cbc64e92bb484573e605082

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x31c729c47c14, 0x319299282003, 0x313783b95c59, 0x3548f24c2610,
   0x3197aa486210, 0x18f3955270, 0x1a94615a3c, 0x195c6dc2ae,
   0x33671b89763b, 0x32572a6cea71, 0x33e599c0b221, 0x3547ab9d5a51]

def area3 : Nat := 0xb4c801a054800000000000083b10aa5c396c1c8d72350a12b06557850a18d1230f8a00367428d7c3100044c00ae025567be46ff96037bda358a80200005db51a10d9f3896ebe0050009bc04e9e144805264ccd07ac01f3a68f9d12123538d5e8810100046850a1000034005020041a1144453a63068d180000d9d7869eb574a042406bc0b75c60a1a0ad00ac32d4d0022fc0107cec21f667ce8c3e746942005e017af55100005db97ee80

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x31c569e8e01f, 0x32e599c03c13, 0x32e8e3d14677, 0x31c781d4300f,
   0x3528c2ccb03e, 0x33d92b88ee0b, 0x33671a347c35]

def area4 : Nat := 0x4000000400000000a04000000000000000840c101840a00000000000000001000010000000000502002000000201040400400043050800000041000000000000000000040008400000000010084020030406102000010512101000240881220080528502950a0000305441520010a1400002141356add0d50800280000408000100a640d58140b54a04e90011500510550001285640000506012a36f90a000a000a501c0025eb8924088

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,0,2⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,0,2⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1865

namespace Seven.GateStar.Bank

theorem r013402111 : AllLabels ⟨0,1,3⟩ ⟨4,0,2⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs402F.fits Hubs111F.fits Hubs013N.sound Hubs402F.sound Hubs111F.sound true 2 Joint.F1865.selected Joint.F1865.complete

end Seven.GateStar.Bank
