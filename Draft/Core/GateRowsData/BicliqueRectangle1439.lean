module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs003FSound
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs142FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1439

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs003F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x47674731811016, 0x475443837cc027, 0x57f02701811016, 0x544ff9a37cc027,
   0x43d4d71c094c2c, 0x4e900701811016, 0x5c0a2aa220a616, 0x4fa5ba3a71aa27,
   0x470a28db7cdc2c, 0x82974a7a91351016, 0x82cbf52730e11016, 0x84c7ce18db7cdc2c]

def area0 : Nat := 0x1420400107d4ffbbef23ff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x4168580554a616, 0x68e9a6ac48dc2c, 0x86cea3a57181aa27, 0x5ff3429a71aa27,
   0x58338889811016, 0x540f09c1351016, 0x54f11374e0a616, 0x8795edfa90e11016,
   0x4d29c9a37cc027, 0x474d19c1351016, 0x8d4c07488d547c16, 0x50300701811016]

def area1 : Nat := 0xa890024ac11bb6dcdb1cd00

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x415009a220a616, 0x55ac6aaa20a616, 0x80950e53ea71aa27, 0x835503b79ce0a616,
   0x49e1b81299c627, 0x4da2f535147c16, 0x80cd0aa1c299c627, 0x6363488b4cdc2c,
   0x5a626a2c08ea2c, 0x6aac99a1b4a616, 0x5c0857fd54a616, 0x55c684d13daa27]

def area2 : Nat := 0x5546aca31afe140800a01001

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x8059354385147c16, 0x58ca7889811016, 0x8d47070a3ab9aa27, 0x8d40a7488d547c16,
   0x46f523b269c627, 0x8dce03853c6cdc2c, 0x8e870e07fd54a616, 0x634f83a380c016,
   0x8e802ac889811016, 0x442bf9c0ee2216]

def area3 : Nat := 0x3f524533846dd000408000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 98 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F1439

namespace Seven.GateStar.Bank

theorem r012003142 : AllLabels ⟨0,1,2⟩ ⟨0,0,3⟩ ⟨1,4,2⟩ :=
  Masks.labels Hubs012N.fits Hubs003F.fits Hubs142F.fits Hubs012N.sound Hubs003F.sound Hubs142F.sound Joint.F1439.complete.read

end Seven.GateStar.Bank
