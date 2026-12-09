module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs023NSound
public import Draft.Core.GateRowsData.Hubs102FSound
public import Draft.Core.GateRowsData.Hubs311FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2210

def table : Masks.Tables := Masks.Tables.stored Hubs023N.chart Hubs311F.chart Hubs102F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18c1d81609, 0x1a9c1dca28, 0x1a82b48613, 0x18f2c00802,
   0x1a9ad0bc02, 0x172a307609, 0x1903bce604, 0x18c3b1603b,
   0x172a3c6620, 0x1a9c60fe1f, 0x197aa0ec49, 0x18d9688404]

def area0 : Nat := 0x1ba62003f232c8042012c1ba6b089fb3000000000000008941cc65b507c45a199c601000005f5278ec0000000003ed62081be62003f232d82d21b2c5ba6b08bff324800002080000efffffefbfeffdfffebbbfff7ffe7d42f69efffffdfffe7fca34bf78fbf6db41ff0398fff5e7820000000f63ffdfffe5b4ff9dffe7ff6fe5ffffbeffffdbaeff16fefeff5f7bfffdcc6cf77ffefb5bffefeffff67bf7f7affdbfbece7fad4fb5fffe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x172ae0e618, 0x1a80ec3c1d, 0x18fa7ce841, 0x1569c43a14,
   0x1a81cc3a10, 0x1a9b884209, 0x18fb94ac12, 0x1a9b9586b7,
   0x1629d87634, 0x18f3c0fc04, 0x191bb15a76, 0x18f0f0240a]

def area1 : Nat := 0x1041bedd6517a5fb8fa00def72630000ce1c000b00d6512980860b6dc530ffd5dfc0c81e95b6fc000ffc09600080c7000000002a880000a0b3870000aa20000000ce1c0000000000cfafe8bbfcff277f4f7bffbedea3bfefff7ffffa8a2aaa8020000000b64c0000f401900000000b64c0000f400000000000fdf5beffffd679fef4dbcafaded536f0000f6d7b8ebfeff7dffdc9eeffff76dff7ffffafadeb7b6ff70dffdc964bf6ff7f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x19ec79243b, 0x184ab40c01, 0xb98e63d, 0x15a1a87404,
   0x173230e602, 0x1a9ad55a04, 0x18cab50816, 0x1a9b41542c,
   0x1aa4788427, 0x1732e16873]

def area2 : Nat := 0xd017001bf7dc416b5efd7ff37bdf3b5ff9daf5f6c9f01fc01f09f00136ddc21ca5e197e63529736dff9d865c000f09b401ca5811000009004c14000e6340000003fdd00000004012992b08f0013ffdc61eb5efd79b25bdf3fdc000af5f6c9b08b4012010a84221ad9700008004614000a00c000000098c6218e94ec9b887bedfe23ca5c000e637393a48ff9d8248184fa9db86ae5bf970800f960c439031ac400000003d00003d2b0883f97

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,3⟩ ⟨3,1,1⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,3⟩ ⟨3,1,1⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2210

namespace Seven.GateStar.Bank

theorem r023311102 : AllLabels ⟨0,2,3⟩ ⟨3,1,1⟩ ⟨1,0,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs023N.fits Hubs311F.fits Hubs102F.fits Hubs023N.sound Hubs311F.sound Hubs102F.sound false 1 Joint.F2210.selected Joint.F2210.complete

end Seven.GateStar.Bank
