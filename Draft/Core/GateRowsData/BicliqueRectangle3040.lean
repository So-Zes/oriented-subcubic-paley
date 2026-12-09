module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs434FSound
public import Draft.Core.GateRowsData.Hubs442FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3040

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs434F.chart Hubs442F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x9ac9adb7c0eaa871, 0x8e4e88695b85543c, 0x8c46c9977449543c, 0x939bd17a9d247471,
   0x97d173756af5c23c, 0x8d58c626bc89543c, 0x9b0c2de8c1c6a43c, 0x98cb25e5438a3871,
   0x9b9dc3aa01d230e2, 0x9d0c3403d461c23c, 0xb54da528c1c6a43c, 0xab49e6295b55543c]

def area0 : Nat := 0x15027a40003b0a0000000293afec686ab7e3820a1ccd18200

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x94ceee15e0eaa071, 0x924a87491385503c, 0x94d15227a2a07471, 0x931a66c5438a3871,
   0x8c4a47a655507519, 0x8d5aaca2a1d2a4a9, 0x8d9e91e3139074a9, 0x8e4fc5b263163475,
   0x9a87ed97519aa23e, 0x8e59685488cd58e3, 0x8d4ff501b1d232e2, 0x99486ca540eaa871]

def area1 : Nat := 0xd1f800000004100001004800800079c58030000405000000051cd040d8cc4316189801397c003

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x8c54b1832b85543c, 0x8e504e27a8eaa871, 0x8e594de8b9c6a43c, 0xa58827193385543c,
   0x8e49f1d32b85543c, 0x4666671d44ea3e, 0x588958d38cea3e, 0x4632a5638cea3e,
   0x4c4f671d44ea3e, 0x8d4c5561b1d232e2, 0x8d462ab650eaa871, 0x8c4a71d32b85543c]

def area2 : Nat := 0x24003c80000a8000000002fa01000a0080020002800400be8827305800014e20000000d17905051890d682730dc90714f6

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5491e93385543c, 0x949a4741b47aa6aa, 0xa5222a8a9d247471, 0x4cb1895b85543c,
   0x8c54e65a839074a9, 0x587183290dc2aa, 0x4bce41ec6aa2ae, 0x4007356555cc03,
   0x60a3950d35cc03, 0x4e63957468ea03, 0x402be1f468ea03, 0x9aa8d398c1d1c4a9]

def area3 : Nat := 0x210308024000040d4203008516d0bfc0180ef42ae0bec3cc0040010000000000b0410f0e6029044281a103dc3df0e391f

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x52d1895b85543c, 0x658a87c0eaa871, 0x5bb5150468ea03, 0x800fcd4a8a255c03,
   0x4030e71d447c05, 0x5b43d8d5455c05, 0x472735646aaa03, 0x984df18a3b55543c,
   0x9d0cb476c462a6aa, 0x5bd2c91385503c, 0x4bcfa5e0eaa071, 0x473511f468ea03]

def area4 : Nat := 0x823c08e32cd09500020bfc27d09cb2be08c3298086000000060500008818108041030d200200400009244843013

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x85c00e656468ea03, 0x4c4ac71d447c05, 0x400758d5455c05, 0x400e35646aaa03,
   0x8f4550e730e63405, 0x4e5231fa195c03, 0x838a6861fb05cc03, 0x9cc46be1e9c95803,
   0x995c8db375423ca9, 0xa4a8ed755c0aa871, 0x988d2ab653faa871, 0xa58a6d8a839074a9]

def area5 : Nat := 0x8479026d0cc4229476c3e0003539b0fe41eb4ff43e90c891200000020000000004d251002c0000000019000901b002d003

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x54b1895b85543c, 0x4751e7e4ddc4a9, 0x4934139461c23c, 0x8da167429c62a6aa,
   0x9254e6f8ed15543c, 0x8c49b1d32d0d543c, 0x9286ca77c385503c, 0x4e6151cd35cc03,
   0x400ac1f468ea03, 0x99c7add51a1aaa03, 0x8586e877e97d5c05, 0x98ccaec7aa72a871]

def area6 : Nat := 0x14572130411215000000000011050431001001010c000130500480008464018b0920020000420006203c20a0000800e013

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x8e67c968117dc2aa, 0x8d46c9293449543c, 0x948c4f48ed15543c, 0x8007aac730e63405,
   0x800e7511e9c95803, 0x654ff1fa195c03, 0x9ca3299713fea071, 0x5871895b55543c,
   0x8e6a8f838d1d503c, 0x96e152b828f50c03, 0x8014686a7b64be05, 0x870e71a2fa155c03]

def area7 : Nat := 0x50da41fc07e00310dc000000243d902f411909e406d04e4280000000186000046308420020114082010067e00020060016

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

def hubs8 : List Nat :=
  [0xa54df1456bfaa871, 0x98ca1398f50d543c, 0xab26ce457468ea03, 0xaba2a39aaab1c606,
   0x802163f8ad555c03, 0xaed36728dd447c05, 0x9a86d397c385543c, 0x404d91f468ea03,
   0x4028571d447c05, 0x400e45f0f8ea03, 0x8d4a6a98f1c6a43c, 0x814bce457468ea03]

def area8 : Nat := 0xc7082628b490e09001180000b6e2cf8b4e2d70b2e2ddcb040000000020800000000c20020080024000802280100238000

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x8d4da365438a3871, 0x9c93e538c1c6a43c, 0x8e52cde8b9c6a43c, 0x9965c6e5438a3871,
   0x800e75182a155c03, 0x400e65646eaa06, 0x901fec2544e232e2, 0x8c54f4ca8449543c,
   0x4485d3aab1c606, 0x5f5538c1d1c4a9, 0x690ad7a8eaa871, 0x8c4fca17246eaa06]

def area9 : Nat := 0x300000000400009052590000241496524849242410900280000000001e80000120036039800e01780f600180ee01d8070

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

def hubs10 : List Nat :=
  [0x8c597421caba3605, 0x400398d1d5c606, 0x4e4395646eaa06]

def area10 : Nat := 0x21400000104850208400000000510144871214401001408500000000000000000000000000000000000000000000000000

theorem checked10 : Covered area10 :=
  Masks.Cover.packed hubs10 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) ||| ((area5 ||| (area6 ||| area7)) ||| (area8 ||| (area9 ||| area10)))) = mask 392 := by decide +kernel
  exact covers ▸ (((checked0.join checked1).join (checked2.join (checked3.join checked4))).join ((checked5.join (checked6.join checked7)).join (checked8.join (checked9.join checked10))))

end Seven.GateStar.Joint.F3040

namespace Seven.GateStar.Bank

theorem r133434442 : AllLabels ⟨1,3,3⟩ ⟨4,3,4⟩ ⟨4,4,2⟩ :=
  Masks.labels Hubs133N.fits Hubs434F.fits Hubs442F.fits Hubs133N.sound Hubs434F.sound Hubs442F.sound Joint.F3040.complete.read

end Seven.GateStar.Bank
