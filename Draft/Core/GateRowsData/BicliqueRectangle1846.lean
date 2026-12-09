module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs234FSound
public import Draft.Core.GateRowsData.Hubs344FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1846

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs344F.chart Hubs234F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x10f3493659, 0x10b2964a7a, 0x113bfa7c59, 0x10618a9c08,
   0x1050c58620, 0x1053121a10, 0x1172ce0a59, 0x11322e0ab3,
   0x1184da4a7a, 0x10516e6c7a, 0x107b653659, 0x10794db8bb]

def area0 : Nat := 0xd007101c007501900400000030014404000902400000035013d8fa6de59fdbf0000aecb3cb84537dcdb4bbbfe7da789741

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x10c1860ab3, 0x10a1ba0ab3, 0x1051366c7a, 0x1053493659,
   0x10528e4a7a, 0x10c4ba0ab3, 0x1480c1fa59, 0x1054d92408,
   0x105a7c9208, 0x106455d808, 0x106cd92408, 0x100c55d810]

def area1 : Nat := 0x882d8c663bc4b588a84f5fbbd8c612c66af8829cf7eb3e4b7d67f59f110e6530000184d67c4c3cc7e498d67d59cd32f4c1

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x8c61a10, 0x11c0c13659, 0x124495b8b3, 0x105455d810,
   0x1230a26c7a, 0x1108620ab3, 0x1124b9667a, 0x10bc165cf4,
   0x10ba2e0ab3, 0x14a9264c08, 0x128b949208, 0xb129c08]

def area2 : Nat := 0xfeff90dfdbefb7baef92d8e7c942bede39eeef79afbbfffbfae7f8d7b00cc03336e995d7fc0c202835df832f9f7fb7fd97

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x9898620, 0x9258620, 0xbb21a10, 0x121a4dd810,
   0x11d4989220, 0x121bd52408, 0x1053d13659, 0x105bd13659,
   0x107a8e4a7a, 0x10bace4a7a, 0x13c4967c59, 0x1232ee4a7a]

def area3 : Nat := 0xa47d757bdfd777ddf7f7f0001f7b1d9375fad63d379c5bf57000106d38ac6396dbd9ee022082038e40106fbd92c2929669

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x105c8db8bb, 0xa4a9c08, 0x13bace0a59, 0x10f3713659,
   0x10118a9c08, 0x1008c58620, 0x1023121a10, 0x11f4989220,
   0x1243d52408, 0x1054567c59, 0x10526e4a7a, 0x134c967c59]

def area4 : Nat := 0xd92f765f9afe2bf9fd4210001b4338a5c17a8a5304794ff6f90240000fe0000aeec5140ee83580ef03b09a6c5148f2a709

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F1846

namespace Seven.GateStar.Bank

theorem r013344234 : AllLabels ⟨0,1,3⟩ ⟨3,4,4⟩ ⟨2,3,4⟩ :=
  Masks.labels Hubs013N.fits Hubs344F.fits Hubs234F.fits Hubs013N.sound Hubs344F.sound Hubs234F.sound Joint.F1846.complete.read

end Seven.GateStar.Bank
