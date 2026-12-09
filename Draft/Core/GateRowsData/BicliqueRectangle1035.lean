module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs231FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1035

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs231F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab4759aab, 0x1ab3e4e439, 0x1a9c74e816, 0x1a93954071,
   0x19cc71c43b, 0x1ab46ce816, 0x194390e639, 0x1a8b98ea03,
   0x1aab855404, 0x1a7c3d9ac0, 0x199b910e2a, 0x1732207205]

def area0 : Nat := 0x33a50003def510779fef2c800a08500def354d0df77ff900008a48433cadd967dedfdec4041ae424871b7cd3de77fdb12507640400ffcda47ffbffec00066b5509b7b4490f7fdf790000bac5417bfd9a676cdffec000ceb4000f7bd441bcffbcb20028a34037bcf4103fffffa4000229210cf2bf649f7b7b6b10106b90921cef710f79f5f644949db81003ff2401ddeef7900019ad5427def1003d7f3da40002eb9505eff6009db3cbfb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3548f1c87c3a, 0x18a2a4ec3c, 0x16f9c87a03, 0x18eb90e606,
   0x351621cce049, 0x1a7c3d807f, 0x1ab469c09d, 0x1a2470ea01,
   0x1a8b915602, 0x33e8f1909c47, 0x3538cbd5ba38, 0x18038d5202]

def area1 : Nat := 0xb0ce130dff7ecba083ce7d6957b50283ffdfbcf4217bd7fb5afceaf23245f792080ee7fef5f2304824a059e4c203d8eca129c0a600902f5b3081e6568141210f83ffd4f701a0cf17bb522c8020820eeb300011a5d6d6c3384c3769fb2e820fbce6b35ed40a0fda7e53d294e616592bf3abc800029708243b8cdbc7c8c5b410817fd3088ff3b084a702980240fdfcda4bbcbed604847f4fda5ffc3699640f6d88b216d00829ed90844ac02b4

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a9394e24c, 0x1ab43d906b, 0x19d3750e5c, 0x1a94615a3c,
   0x19c3955639, 0x1aac795672, 0x18eb98e403, 0x18f34d5602,
   0x1a9c64da00, 0x1a9c78e439, 0x1aa3815a06, 0x1a9c74da01]

def area2 : Nat := 0x868e0050046c99b6d6c21d4755010005195cf3c0045b4f659ac0a841841b908a085e9774a4c309a64650f7eec21db7d79f48444004c57b999005ed33d043010425105946c1905846d030040888824b1b9208235b28a21a3b294031b2e6db5b28fdbf5406009cf5f7ed00116d5dfeeb02b10e126ae328613a5dbe930c36999fdbdf9b08d7f5fe7d2111e89355fff64015b54bea0c0630b46179192669eb72ca0010baa6096bae58a6afdbeeb

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1aac6ce81b, 0x1aac6d3274, 0x1aab21566b]

def area3 : Nat := 0x20010002c0300040004900000b00c0005b17243000000000028030003843e10c0005904601000000059056410001641000000000016415904000000010100000004104000000040146168030001c85bc0c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨2,3,1⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨2,3,1⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1035

namespace Seven.GateStar.Bank

theorem r004231111 : AllLabels ⟨0,0,4⟩ ⟨2,3,1⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs231F.fits Hubs111F.fits Hubs004N.sound Hubs231F.sound Hubs111F.sound true 0 Joint.F1035.selected Joint.F1035.complete

end Seven.GateStar.Bank
