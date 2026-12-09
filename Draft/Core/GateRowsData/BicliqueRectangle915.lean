module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs021FSound
public import Draft.Core.GateRowsData.Hubs411FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F915

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs021F.chart Hubs411F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3558db90ec39, 0x353761c85407, 0x35592b917601, 0x30570a450200,
   0x3568ebac7620, 0x3567aba12072, 0x35672aad1c10, 0x34175b852272,
   0x35690c759881, 0x3518d415c8ab, 0x32472104780a, 0x298492008023]

def area0 : Nat := 0x10820003e57d43770dba5c00000080007e1d2047e7db8600002920003f9fb21f39ffe7c0007d0c000bd53f9ff43df930001fd30003ed70c41f9f7e7c0004b4c0003f5c3965c27f9f00016910003fd70a01f897e180000000000edec000fde58c700000400001fff0003b786f5800009408a27dc0000fde7ff700000002003eda0001f714b080000000e127a4c0007dc5b61000000075c9ff30003ff8ed940001d408a07bd80007dc0482

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x35675a38e608, 0x35099ba9c844, 0x35671aa4e404, 0x2ad490e43815,
   0x30878399665a, 0x351722ed5a72, 0x31d702ace806, 0x2eb5aa44ec10,
   0x33e92b8cf220, 0x3528eb907c01, 0x32e8d390e870, 0x3255daac3c0f]

def area1 : Nat := 0x2c2100035a9f0afee3f18c000f08c000d6a4088df2f509000100100035890002c205004000f00c0005e8e401feaf68b0003ca314827aa0603febf08c00042001a0deae108320734b00004a010826ab8023661dfaca00fcf4000f21f4098e8ab9e080b218000390b0221c87a068882c874000f73f21cb49fe4f00036190002c039007faf2a79beafeb4000f3803900a0bf5f06111940002f2bc470d81ffad1865ac0000efae008f6bf892

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x356401244e0e, 0x33e8d465ca72, 0x290200f43e00, 0x3538e9c84004,
   0x321662e55874, 0x3569e2ad0444, 0x3565da046801, 0x318842049839,
   0x2e6499c87207, 0x356732ece439, 0x32a92ac49c41, 0x32d76200e65f]

def area2 : Nat := 0x4000100090375d0002d7d2c61e516410000f10c4107d55b7400011042481e590000d15bd940006490b60b084515fd5d515000392c00020000001a416d900004410000e5a8011b5fff7500011040002c031044d113445124bfe0000470000000005b4d6f11840003ffc000000056d14b012d00004f10000b289650de714c400025e40000000b79b22cccb00009ff00000001284d6d11c400013c400008825a4b7bcbfe000067100000003fe6

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x31e841243c0b, 0x192b914608, 0x18ea4d2451, 0x19f2ec7210,
   0x35382bb0ea39, 0x33e92ab8e404, 0x33e923202006, 0x3255c8c84005,
   0x2e457aad240f, 0x35190be1c8bb, 0x325722b1543b, 0x3257c2e49c0b]

def area3 : Nat := 0xc904000a08bc65f49fa47900e0107003e73d024000fd8d0000000202c80f7657d9734524a0000fcafe73f4a7d25fc9cf720003c23b08ec214901243b48f6510003e53b4b424169176510000000900f1094013247d00440002100004100000061248410020800001497000018452060020610c0079441000611e51000a0800003a48000228a820c4030611a4179440008e39e51000a18479456518e3a18e061200106100003004000863a085

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x3218ea041002, 0x2db57a48803d]

def area4 : Nat := 0x50454110000000000000000000100000000000000000000005044000000000000000000000410104000000000000000000000141100000000000000000001050440000000000842000000000000000000000000800000000000000002000006000000000000000010000020880000000000000000000008420000000000000021080000108000000000000000400000822000000000000002188

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,2,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,2,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F915

namespace Seven.GateStar.Bank

theorem r004021411 : AllLabels ⟨0,0,4⟩ ⟨0,2,1⟩ ⟨4,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs021F.fits Hubs411F.fits Hubs004N.sound Hubs021F.sound Hubs411F.sound true 1 Joint.F915.selected Joint.F915.complete

end Seven.GateStar.Bank
