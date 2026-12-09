module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs013FSound
public import Draft.Core.GateRowsData.Hubs513FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F579

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs013F.chart Hubs513F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a2a987c17, 0x1a2bb87817, 0x1889947c27, 0x1811205c0b,
   0x165284a40b, 0x153240480f, 0x1a13247824, 0x19a1c46c27,
   0x2ca4f9404a02, 0x1a2bcc6817, 0x1aa44c6c17, 0x1531f46824]

def area0 : Nat := 0x3213b0864858d1e3ea6793cf7

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x19ab295424, 0x1811d49a2e, 0x18ca78ca2e, 0x17e1e0a005,
   0x17a9e06c0b, 0x1652849e0c, 0x164a78ca16, 0x17e1b46817,
   0x1812989424, 0x19a1b06c2c, 0x1821c06c2e, 0x1509a09e2e]

def area1 : Nat := 0x18ec547036812614948424000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1811a0ae2e, 0x1a2ba02e0f, 0x17824cca0f, 0x1811e0a013,
   0x198b287017, 0x1a13247817, 0x1a2b107c17, 0x165a60d417,
   0x1a2a991a17, 0x178298de1f, 0x17e34cca22, 0x1531f46c24]

def area2 : Nat := 0x4a0328fca22080840120231c

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1812989a24, 0x17d9f8a224, 0x171284ca24, 0x1509b4d024,
   0x1899a06c27, 0x19a22c6c2c, 0x17e0e8682e, 0x1a1268d836,
   0x2a6378e06c19]

def area3 : Nat := 0x140090021041006098a68000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 98 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F579

namespace Seven.GateStar.Bank

theorem r002013513 : AllLabels ⟨0,0,2⟩ ⟨0,1,3⟩ ⟨5,1,3⟩ :=
  Masks.labels Hubs002N.fits Hubs013F.fits Hubs513F.fits Hubs002N.sound Hubs013F.sound Hubs513F.sound Joint.F579.complete.read

end Seven.GateStar.Bank
