module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs434FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3035

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs434F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd3e671d591709219, 0xc75ece6609e41c04, 0xcb20ebe43200da3a, 0x68324722e4e435,
   0x6ad33843656487, 0x68f2c6b1acc654, 0xd5a550f4d9c8b655, 0xcbe1ce14b17c9e40,
   0x6671d6e300660e, 0xd3de4c44f970821c, 0x6acfa6db596e80, 0x695367fbc8ce1c]

def area0 : Nat := 0x1064403130e0030e6850935a056f062a4130eb850d1a2e4330000401121040242084a412484c517b400242284960248169

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd5a10ec6eb016425, 0xbe9c4d64d22d005e, 0xcd1bccf4b22c9c3c, 0xcb248b8391b8d24e,
   0x68d349236d7263, 0x68ec7601e4720e, 0xc3d8ab3391540e04, 0xd262cdb4b188a639,
   0xd327333853e1645d, 0xbe1e4dd449c8aa0d, 0xd2e7524632e55639, 0x672e44c9e4b802]

def area1 : Nat := 0x928e48d042108002401b0000009096ce1b80220084948e08d0000000300c00021a60090cfc86b8084339802433c0cbc401

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6831667ae4e46b, 0x68cf24f9e4a60e, 0xc21d4792d0cc0e00, 0xcc5e8ec4b2008039,
   0xbe9c8cf58a48f440, 0xcc9e4e455a4d0e45, 0xca9bcc0438f82007, 0xd05dcb9401d07831,
   0xd5a8316872e4e435, 0xb91bc96359848039, 0x33387bc96455, 0x5d8cf54a590040]

def area2 : Nat := 0x153000012c0000000030c0c004b0411106410c0008501027819e05a40000000128025814005a4092042009e0008000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6550f721c8aa07, 0x683167833d7231, 0x6ad0b762c8cc07, 0x5dca74b1ac9c35,
   0x5fefa6b318ee4e, 0x659244e9dce44e, 0x683349233d704d, 0xd25f4d6679c8b24e,
   0xd3e2af26caad2a39, 0xb5558672a8b01007, 0xcb208cf401c8b249, 0xbe9aecf619e0e454]

def area3 : Nat := 0x800a0000000425402400a40200000099001412a4025007461d0d501000024b71420000c008000908a0000002402d088003

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xcb214c44e9c8dc5f, 0xd05f4ec67a2ce45e, 0xbe9f2d467af51652, 0xd3e1ec54d97c1c00,
   0xb1d66b2439300e00, 0xc923cd65ba590062, 0xd0648cf3f9c8bc31, 0xd066d2467a851463,
   0xcea2ce95f258f035]

def area4 : Nat := 0x42000000000001960000000044000006500c20000000000004000000000128000040a104404014e05301020515000c080

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨4,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨4,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F3035

namespace Seven.GateStar.Bank

theorem r133434151 : AllLabels ⟨1,3,3⟩ ⟨4,3,4⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs434F.fits Hubs151F.fits Hubs133N.sound Hubs434F.sound Hubs151F.sound true 2 Joint.F3035.selected Joint.F3035.complete

end Seven.GateStar.Bank
