module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs024FSound
public import Draft.Core.GateRowsData.Hubs144FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F75

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs024F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x355a3465e4a3, 0x171a8cc228, 0x3483d1c45018, 0x2fd711cc6010,
   0x3466e1845003, 0x3187e1c87830, 0x354a32a8e228, 0x3196a9446022,
   0x3558cb89183e, 0x2ea3919ca201, 0x3396e2dd1a2d, 0x2e4520f8500c]

def area0 : Nat := 0x94000810409fc0810bfc33d020842314517fec0083ff8fbc0420000000153d3dfc39c77fcb6921000006b782043bfaeef080000000015bd0816efff6fc2410001451748c8030e4cef72da48aa0001ffd2020b6977fc25000228006ff0204aff2cf4882508c0002ffb0002fffbef81080000882c96432c0f721df2dac8400083adf0813effbbbc20100008001ae4200fbfea8f892c000800889b00023971bceb6922a8820affc000affc9ed

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3558e26ce062, 0x3549b38d1c28, 0x3258db50c239, 0x336410c44c00,
   0x352901e4a228, 0x31d8028cfc3b, 0x301719c86022, 0x315491c46000,
   0x34b6e1c4c22d, 0x3556a0e45c04, 0x3076e214e861, 0x151a28a230]

def area1 : Nat := 0x4414964d9cf77700015644d940020c3225efffc000dcfd397802800049667bf00037bd8f7e00b421000014b80004ff818c00000260002822000016288ca003000331bd50c00015cf31f816196a1003d7f000073ba10800037d0820968405023d49f5000010c92e6dfb0001010040400000010f4d6f400012eddff0000084000018e00000c2631c0001080000669000075951a60000000a26f59f1000560108000037f8c2077f44901081df9

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x34d5f9a82603, 0x2e3551846c28, 0x3547ea287618, 0x32e8ec34c228,
   0x2a3429347830, 0x352a3ac06218, 0x31c792e0d418, 0x3368ac1d5c63,
   0x31c712884c05, 0x34e63a80d455, 0x31c5194c5005, 0x33f6a2a4aa30]

def area2 : Nat := 0x3f20258258028217286fc1130ce21c2092d26413006ba0b20010004001000081b4dd845260e70012008802284c83fe00802c28610001060008c4bec5174ca00822da55642f0d72c000d30f0a100011c900838cd488ccf40002aff82888f43352ad41580000abe84f02fe810082c818c00010442aeeabd65212dc273c00082385acab685feab7808600038e6039e8af100b0cf15bc000ebec060abec54ba26c04b00038e20b62a6c63132ee

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x32c54a286003, 0x3338a9847003, 0x2dc3a9846401, 0x33697c6d3635,
   0x3567eb95ae70, 0x352a34354628, 0x2f671a1ce430, 0x319518f06017,
   0x3547eb884818, 0x1a34753618, 0x19b3f55630, 0x3557eb50801f]

def area3 : Nat := 0x381add63ceada0ad8000eb7800022b88de39eeafa29ef8fa0001641e267effacb0002308e0a20001afe0903a4c29ab2d80000a036290e108894840328c0000949ade0b502d2235c4c18381e79aba7af969c486002ec0008905871802000000031f80000090225b0bd2901bffc7f8000824081182668080008184000008029a08c8a931bfee738000200c8a4c0b4001673a8810002a82696388203009d70680000a2eca6922e486121829bb

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x2c44d9045e00, 0x2a446970a205, 0x32a6e320ea5c, 0x2f671a1cc232,
   0x33d8a3a4c229, 0x32350228941a, 0x3468ca8c6017]

def area4 : Nat := 0x414000000000010d643100000000004000000002180860000000017000000000000000000802680aa00c00002180860000004b08c42000010e60228000000000000000000000000000200520104040000000020400000845b7008000043fd4d60000000000229b456739f46580000082492026141c8408110000000018080427b5c0865a5800003901a40181297c39849e000002001082086b1b39f4a18000808424a082037824a0081

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,2,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,2,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F75

namespace Seven.GateStar.Bank

theorem r001024144 : AllLabels ⟨0,0,1⟩ ⟨0,2,4⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs024F.fits Hubs144F.fits Hubs001N.sound Hubs024F.sound Hubs144F.sound true 1 Joint.F75.selected Joint.F75.complete

end Seven.GateStar.Bank
