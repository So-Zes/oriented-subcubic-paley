module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs024FSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F80

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs024F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3558cb88782e, 0x348843c9c879, 0x3528d9d46c06, 0x3557a1e4aa11,
   0x355a3465c63e, 0x35475a48aa1c, 0x35574a34801f, 0x1a94216407,
   0x35482a60e265, 0x18b3c8f255, 0x2f5799c45c03, 0x354712b8e217]

def area0 : Nat := 0x14a526c9bfc0a71df67ffc000072abffbffc29ccffeffa00005998cefeffdbff7bf9bfc0002798000a7b4694afbabde00014e70619d23125d5ffdafc0000080970f7cd651ffebcd700035edadfe7ff0223ffbfff400052949b2abf429cb7deff7000008aa7fedff0a731ffbae80001264120b2fe6ff96b66ff000008682fa8fe1a529feab78000539e1bea3fc496d7feeff000000025c29930002dbaf35c00057909681ee0088b7afffd

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x31b7b1d47c20, 0x322401540c02, 0x333843a97e0c, 0x32c8e1005a03,
   0x2eb4c9c49a22, 0x179274f255, 0x35291ae8e206, 0x35471ab94675,
   0x6a52b7115c3804, 0x352843b9521c, 0x3528dbf4ea38, 0x342711c47003]

def area1 : Nat := 0xe1d7065204b0fbc73612dd6f0231b08a8d2cde6090b69cdb71846009825293f041030ce2ff66f24a80c2c93817c7dff9ee49cb8e700012fe4102f6ff6dd6dba10c8524b68090335f1bdfbef9ed0003bff800673d058401001106ba7ffd0c41efd9fc00c40001afcbfb02487be2798010000269f7dec0005a6f8bf09ac10a0f39bee02295bee7b80100318110465d0c607bb1870a680015bc96da4259ed6c67429a07116590bed8c67b7c941

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x32c711542205, 0x3398da008a0d, 0x2cf572349413, 0x32472ac8f206,
   0x2fa791c4a81c, 0x3528433c4008, 0x31c57284920f, 0x1962c8ea55,
   0x33375ac8e038, 0x31b74a00940d, 0x2fb71b50e23c, 0x1aa2590055]

def area2 : Nat := 0x6bfc0000000e640000cc60900a8200000021a6000000002002b98000000262900028cf4435aff000125bf55c000a96927f2b580000002e4b0000000494527f000127f7914000311927f496c000496c7280002e48496dbee5394020739c19467d8960672cbbf000319b46a48026ca59ef1a4069084ec000673d1316b2dec31905cd3833abcf19259c636d842073999e62698000633d6a70001cd743138ff182d9fb93b44b0fffd0c465b177a

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x31b551c47824, 0x31c71ab8ca05, 0x32c8cbb16404, 0x2f24b1c41806,
   0x3549ac948803, 0x31b702a51c2e, 0x35275ab87024]

def area3 : Nat := 0x2100a480082400ef02dc00000d208602ba0ae32decebf00f02102080860000c27829cc27b3ff00016d80ba96ff0fb94554a1c0600a282ca0eb833e00531db00034ff000400108014f58b280205be4228c8b6248d35c08402922ff0be83bc0bfc00003482180bfc2ff0b483ff0008084082023800000840a7208acffc0000b602ea0bfc3ee0101287018028e0b283ae0ca8000c76c000cbfc2fb00042fa43d62ca00802e808a022909230c3

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,2,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,2,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F80

namespace Seven.GateStar.Bank

theorem r001024414 : AllLabels ⟨0,0,1⟩ ⟨0,2,4⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs024F.fits Hubs414F.fits Hubs001N.sound Hubs024F.sound Hubs414F.sound true 1 Joint.F80.selected Joint.F80.complete

end Seven.GateStar.Bank
