module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs504FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1922

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs504F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1aac6dc4ae, 0x2e3711d47026, 0x18e3893675, 0x319570e0260f,
   0x171aa47830, 0x3558d8f06013, 0x18e389223b, 0x355551c03e1e,
   0x2ea742a4e03c, 0x31c703282006, 0x1a91c47c27, 0x18e388ea16]

def area0 : Nat := 0xd7dffffffff2dbffffbcff4fd463daef7ffd7ffff6deff59f939cdb7b6dcd9f3f7c4f6b67f5ffd6ff5bfd73e59fd7ff1df67c9bff437d5df735dbbf7dfedff96f7dbfc6761ae863addfa7ea5bb9b6e1ba96bb187a7af5f7ffffef7cb6ffffef3fd37518f6bbdfff5ffffdb7bfd67e4e736dedb7367cfdf13dad9f97fe5b996df5cf967f5df865d9f26fdd0d6577dcd76eddf7fb3fe5bda6de19c82ba18ea73e9fa96ee6db86ea5aec61e9eb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x34e892a8e270, 0x35486b89c09c, 0x3156c9c47c38, 0x354a94387c28,
   0x3548db89c0ad, 0x2aa37980a003, 0x305701844218, 0x1aac6d5c3c,
   0x3388cb0c7838, 0x33e5b9c4a81e, 0x1aa1c47005, 0x18e38d5270]

def area1 : Nat := 0xb5a6672adb6d79890251fb73cd4835847942fe2e5c1c44fc97ffdfff7feefdfbbdffffb97f4d511c443110574f7d35c401df7c7b7dff679c9e7279f5fd5955fd9f90df4bed27b4bf947ffa67ebff7f7c9ff7ffdfffde42198ca30c942630db03e50b0000000806b00da02a80b8021ff67fffffabafee9ffffee7b5354d321044519577dcd714a77df3edf7fd9e7279c9e7d7f56557f67e437d2fb49ed2fe51ffe99faffdfdf27fdfff7fff7

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a938cea3e, 0x1752a4ec3c, 0x31b57180782e, 0x19b38d523c,
   0x1a94715c71, 0x1a9470ea38, 0x3548db801a0b]

def area2 : Nat := 0x10125108400000840000400518bce6f358cf2d215c269095d6364a412ca09a92c04a29264f54108073a31287361c696d549430ff4273009495139f42147d442047d052444944ad575557ff7effffbdebdeb75a7d3742d84b6c2900a202940201395462f39bcd633cb485709a425779d9eb86f2826a6b5128a4993d504201ce8c4a1cd871a5b552d8cffd29cca652d44e7d1b51f510811f4149112512b55d555ffdfbfffef7af7add69f4dd

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨5,0,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨5,0,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1922

namespace Seven.GateStar.Bank

theorem r013504111 : AllLabels ⟨0,1,3⟩ ⟨5,0,4⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs504F.fits Hubs111F.fits Hubs013N.sound Hubs504F.sound Hubs111F.sound true 2 Joint.F1922.selected Joint.F1922.complete

end Seven.GateStar.Bank
