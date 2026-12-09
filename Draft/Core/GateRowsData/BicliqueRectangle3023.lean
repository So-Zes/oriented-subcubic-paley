module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs141FSound
public import Draft.Core.GateRowsData.Hubs345FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3023

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs345F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x351561c87c01, 0x35686aed4031, 0x31972274e439, 0x31d71aace415,
   0x356722ac7c2a, 0x34d6e2f4d86b, 0x3568eaa4d639, 0x33680b915074,
   0x3377e9c8922a, 0x3157636d8672, 0x3487cb113a39, 0x35687b915603]

def area0 : Nat := 0xa802080016c02b76ba5ef52ea59a1e05f8a3a00000000000001dc000dfbd35f010cc2fb7ecdc31e0231b01add82a7b7cfd00685887f6fd98b606547bf6ea989309ffb767c78f973cfaa372c7818c6c5d576365cf36ff84a005c1d7d6000005401400d76cf957f6efaa140000b008d53f34109be1c000003002cfbf724faf012f5ebb678f00b77d1081621fdaf6e859a0c4e87bf4f8d8432f958000797000d27c4a2e7c1d39ec450d263cc23

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3538b290e431, 0x3568e9d47223, 0x31d74b007202, 0x34985b61ac61,
   0x19d405c896, 0x317722a0d63c, 0x31a6e99c7222, 0x32f8c2ad264e,
   0x34f559c89404, 0x33e9cc758662, 0x348953913a8b, 0x33372375645c]

def area1 : Nat := 0x1b403b000bf8000000000003fa37afccc0b1ac03d1c24048a32044e9403780ff7c044af8805a6897f80ff477cb85ea1e9de8dc8fd303e3100d2e810076dfdbeaa747fe000344804000016daa7fe035e051d4741a380993600291d1a41185068fdec013005ebc00018343400f3a8edfb000864fd2676dfcf9ef8001ac0030128000df0efffd3a0c6d139f3980167d80057a7eb374ff8009160197eb41a33f90993080113f4240055014ed8d

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1964594839, 0x30a5fa28a44e, 0x3506b27ce239, 0x33a722ad3a39,
   0x2e64aa187a2a, 0x2e455a0c7a2a, 0x3518d390ea02, 0x31d6a208ce30,
   0x346390f87a15, 0x3466226d1230, 0x3508ab854839, 0x32c8529ce44e]

def area2 : Nat := 0x7b00240460003f0106000000000000019476bde8afcffe03c395b140010002300014ed8000ec2490198070fc063c74a00040000217f9debfafff3400001fc009965c0439a026cde80005301223ef0003785177c04e5a86f00125d12601dc051080000c480004d00346e901e1e807be400001d817ee400000bbac06dfe0348000000000003b80fff7480d17400dba540387a3fefb2c004d7047007f002424a0133f00d21c52701ac051

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x34d7337c7a15, 0x356351046e18, 0x3528f3b9ac9d, 0x2fd519244601,
   0x3488c26ce43a, 0x16021c721c, 0x3567ab757a8a, 0x35687b15405c,
   0x34e872547431, 0x32a86af8e862, 0x34f6c9a82001, 0x34786af92431]

def area3 : Nat := 0x7c2974e1f0000036fc008000c01968c53e10caa9d1000000068777bf57975000001c804000000000000000d3ccc660308049dda33478413a37449008200a1b3ffc7e104805bf0000001003d50e160103a10b00480000270c1a000801a08080120000042800000380003e7c6002e0000000000000000200011000001e9c8800580002800044000010a000001b0003f9d0802b800cd048088280000000000000007a240000201a0a8cd920400

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x33680aad4835, 0x3287eb597a35, 0x31a71ab07204, 0x3508eb595654,
   0x3486f2acd459, 0x2c5539d47a2a, 0x33a8cab4e431, 0x33d85b3d484e]

def area4 : Nat := 0x6ae40000003a0001d980100000000000000000006c00140006804000000138000000000000000000000000d0000000006548600000001aa103b000500c501900000004885c00000003542e4000000382573b900501dec8cdd10006fe00400040002229206c7f80800390009000000000cc000005c5800d09fc90020039008c40104010402400a0be8009be9268400760178902b0337840001f9410352c620d8800df13100550000c880034f

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨3,4,5⟩ true 2 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨3,4,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F3023

namespace Seven.GateStar.Bank

theorem r133345141 : AllLabels ⟨1,3,3⟩ ⟨3,4,5⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs345F.fits Hubs141F.fits Hubs133N.sound Hubs345F.sound Hubs141F.sound true 2 Joint.F3023.selected Joint.F3023.complete

end Seven.GateStar.Bank
