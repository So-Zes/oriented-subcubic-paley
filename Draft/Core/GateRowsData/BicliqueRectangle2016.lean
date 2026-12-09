module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs234FSound
public import Draft.Core.GateRowsData.Hubs343FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2016

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs343F.chart Hubs234F.chart
abbrev Covered := Masks.Cover ⟨28,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x10aace0a59, 0xb51fa92, 0x9aa8c49, 0x101a0a9c08,
   0xbb21a10, 0xc968c49, 0x106b924a7a, 0x8e5b8bb,
   0x1053493659, 0x10018a9c08, 0xd598808, 0x1003121a10]

def area0 : Nat := 0xe514e33fdfee3bb8ef945fffff7ffffffffffff69be514e33fbedcc63be20096bf32cf2be1044ebf5afcfbef28bbff7afd

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xb129c08, 0x1063d20a20, 0x1039656608, 0x1071ea5c10,
   0x105a6e4a7a, 0x10f5398620, 0x10a26e1a10, 0x1051ca7c59,
   0x108c567c59, 0x103cd98620, 0xb913659, 0x111ace0a59]

def area1 : Nat := 0x1041b8aee23b88c641b926e2bf9aee23b98ee63a024000b0ae829e1bf641bcaed2bb9aee2b9487e6ba4aae6bf1be401

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1002ac6210, 0x117ab61a10, 0x1004758808, 0x11d2add810,
   0x1254752408, 0x109cd98620, 0x107b0e1a10, 0x1071a96659,
   0x11c0e58620, 0x10f5593649, 0x109b58d449, 0x106cd92408]

def area2 : Nat := 0xfffffbffffeeb3bacf9cf667fffffffc882fffffbfffeffbf8379319000277b0a4800045240008128eb30845359c52e04a

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x10aaee4a49, 0x111cf97692, 0x118d589220, 0x100455d810,
   0xa2a7c10, 0x105cda4a59, 0x107b597649, 0x9898620,
   0x100558c410, 0x1231e98620, 0x11cab61a10, 0x12b5589220]

def area3 : Nat := 0xe53575de53514d5d5575d0003f5d5d7514dfd75751fd7514d04100002720802224039ce73c9da0001b930e31bdde73cb9c

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x1072ee4a20, 0x1000c58620]

def area4 : Nat := 0x1521000000054855210001521548400054855215484000000000000001e400000000000000079000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F2016

namespace Seven.GateStar.Bank

theorem r014343234 : AllLabels ⟨0,1,4⟩ ⟨3,4,3⟩ ⟨2,3,4⟩ :=
  Masks.labels Hubs014N.fits Hubs343F.fits Hubs234F.fits Hubs014N.sound Hubs343F.sound Hubs234F.sound Joint.F2016.complete.read

end Seven.GateStar.Bank
