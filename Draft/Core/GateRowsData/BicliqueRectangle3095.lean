module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs134NSound
public import Draft.Core.GateRowsData.Hubs353FSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3095

def table : Masks.Tables := Masks.Tables.stored Hubs134N.chart Hubs353F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨28,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19d4759e96, 0x18eb3d8079, 0x32c721c8c455, 0x356923912c79,
   0x30f67ac8d640, 0x333842ad0072, 0x1ab43d0055, 0x17d390f22a,
   0x1963c8f255, 0x199be9648e, 0x3568eae4e407, 0x1a7bc95640]

def area0 : Nat := 0x1dc000cbd405f01267ad8600033012a180017fbc99fb7b8000000000000064b9ffe8001fff7cfe03ffffe0007b000397ac973ffd5dbff80017007d01f2defffffefffa0000000bb7ee7ccfdca87cbfdfef267edee01f30b803e80fe0007b000397a00000005dbf75f00027aedfbad80fed8072f56f7fc6df7ffcfffde7e8603f8001ec000e5e8000000176fdd6c07f6c0397affffe36fbfffffb9f1b7d01fffb379ff7effe0004900b6180

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x341923756423, 0x187bc8720e, 0x356964051855, 0x2fa6b1e4aa32,
   0x348963ad005c, 0x2f24b1e4c84e, 0x356723512c40, 0x2fa641acaa1c,
   0x1a7b90f207, 0x3418433d006b, 0x32c79320d655, 0x1642ad1c55]

def area1 : Nat := 0x1d4d800002d4f7c00335fcf00000000000013fa9bffdc5fe0000000ffe6080000007ff304000ec007cd0003a9b01ffcdb0000000ffe60800003ff216027800003ff9fa0000000000006e03b7f5f3404fea6c03501fbf80b0000240003f80006310000026c61e00070b13ffaf01ac000000000001c2c00000006b00f807fe5fc000000000000038580000000d7c3f00ffcbfeb00f800601f80007c00300fc0003e9b187fe01fffdffeff300

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a0c216407, 0x356962751c47, 0x2f57930ce455, 0x1961c8aa15,
   0x155a389c07, 0x199c916400, 0x3165caacc80e, 0x326923916439,
   0x31d7d39d4879, 0x1792587223, 0x1ab3e93a80, 0x2fa72310f239]

def area2 : Nat := 0xebddcbf760005f01fdfbb96038bb010f58057ffbff248658000ac043d60007d76021ebfeac0000000000000158087bc000e3fc07fde01580000000000038bb010f58056000000000000007c0002e01fffeffdfbb9603af7ab0f3f100000000000000015803dcc0000000c09008200003010e30000d2b557b9b88001f87bdfe000000000000000005600f73000002b007b98000000c0438c00075ef55ee7e20007f1ffff8000d00550003880

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x2f2571c8620e, 0x34f8433d004e, 0x341843912672, 0x2f2559000a02,
   0x356923a95269, 0x199c756432, 0x17d33ce45c, 0x199bad2c0e,
   0x34f923919e80, 0x30f67ae48039, 0x2fa6eb3d0e47, 0x34992320f255]

def area3 : Nat := 0xffcbf768a0000036040002403780012f5800000d81000090000000000000066005438000037d701ff5d0ffbc00097ac000000000000000443607b0025fc89b020001a01980150e00000ff5d1008b4000036040002401e00fc00000f2000000000000000008000000d53203b7e35fde00fc00000f244c80cdf8d6dffcbf768a0000000000000002a9903dbf1aff57dfeec00d7f7803f800003c80000000000037f2fdff58000000550036781

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x30a792e4f232, 0x341792f4c855, 0x3548eac8d640, 0x3568433d544e,
   0x3487d3c93672, 0x2fa6a33d7241, 0x308759303807, 0x2a3489303a07,
   0x31d7926cf251, 0x336792acd455, 0x3568ab50f255]

def area4 : Nat := 0x40000005000000000811000000000004280b801a8003300000000000000000000000000001001040fc0000000000004000000000118000000000000000000000042000000000000000000000000002e0068000840000028000f4000000000000000000000000006e0068001f0000000000000f001a880000000c000a0003f0000000000001e303510000f801b801e0007e000000a0003d3c606a20001f00000028000f40007b01ff9fe

theorem checked4 : Covered area4 :=
  Masks.Cover.product Masks.Widths.grid28x49 hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,4⟩ ⟨3,5,3⟩ false 2 &&& exteriorArea = Palette.area ⟨1,3,4⟩ ⟨3,5,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3095

namespace Seven.GateStar.Bank

theorem r134353414 : AllLabels ⟨1,3,4⟩ ⟨3,5,3⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs134N.fits Hubs353F.fits Hubs414F.fits Hubs134N.sound Hubs353F.sound Hubs414F.sound false 2 Joint.F3095.selected Joint.F3095.complete

end Seven.GateStar.Bank
