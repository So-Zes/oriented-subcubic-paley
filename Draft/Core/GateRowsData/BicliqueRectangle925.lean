module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs042FSound
public import Draft.Core.GateRowsData.Hubs120FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F925

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs042F.chart Hubs120F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab34da272, 0xd5a3aab, 0x1ab445f6e4, 0x187b211c4f,
   0x187bc8d627, 0x199c5954a6, 0x1a0b584e05, 0xd59c8ab,
   0x199c749e29, 0xd5a3a39, 0x19d445ba07, 0x15c9ac5806]

def area0 : Nat := 0x161c00f040878c97bf6ebd627dff3bfdddafe6dd9d62b4eb3af7f7cfdffffef1e3c6eb93feebb9ffdd98957c58dfeaffffdffcef76607ff335fc32bff2a7dfbf3f5c9fefcd0f9faec89d4ac6ff776f59bdfbffeffefd78f167cd9b1eb872f7eadf86325cebf3660f9b34bc02f7e0cb9f5e553bf7e9c5870a8c0373efc7bf7ee841f323dfab7efdf9f3e1d59b7eedfaf1eadf8a7e7cf9f7669fbf7e347af3c00dbb1afdd9b029872f08bdf87

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x17da004e02, 0xc755672, 0x1923906817, 0x180274c01c,
   0x1a7b90c82c, 0x1ab2001601, 0xb90e439, 0x1842acda1a,
   0x1791c8ae0b, 0xc759e00, 0x1ab0e4580f, 0x1a7b4cc847]

def area1 : Nat := 0x73abc82b7e74f901afc89d3abc0253efd79f3ed42b51a75eb852c041410f51357eed4ba7efddb83ed5fbd3e8043f6abdfbf7ad5aaf747dfbb7a6080b7ad07bf76c1d3f7ec47bf7afdeaf12f5ebf5e747b01ec05bf7a806ff33afd5d6fc2abfea74e9773c07ffd7fffa9e2e36f17a070f553804ed44c5c325aa9daff7e3ff1fff7bf1e0bf8effffdcf111ffdbf1fefef8e02eeb41ff5de9d57dff13bffefb3a67cf05bff7fdcee7d98dfede9

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x18434d3c00, 0x1a09c80c05, 0x1923900a03, 0x188b74e423,
   0x1ab2e4d604, 0x19d46604b2, 0x1a79e49c2c, 0x167a20380e,
   0x1572a48000, 0x167a602c04, 0x1ab3acd617, 0x1ab4593015]

def area2 : Nat := 0x2859a0400d4e303e6808b7d5ab148d582578e120848f2e7d175d495517dab723c63872e44381020c1171a0c00d6aa2f9566c54376e7dd1faeec80afed0181630180563cc8f1ee88b906ec4734e4d06334be723abfca4fddfe7c49d3026cbc1364e491004d9913208efdffe54a84700bd3061eadbb56e7df8520aefbb7749d973c1137f00bd7b57fedfffa5c07df7fea91f6a7dfff7e9d03f7775bbba421b8a6f097a3d68c3276f9f3764f

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1ab2750e48, 0x192390e404, 0x18eb455872]

def area3 : Nat := 0x80820604440010a5028128002000c508130640000021480000000000004190201000128003000c10000000009602048830c000122a400960000085200481208001952e04b9508080000804384000000004103832800202081811000000000000026cc9331469d8000000000000012000403100000000000000264c0030448000240188062c4183000448a7644980000088000480830004500000c41322009b300cc1120000001040c8a9

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,4,2⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,4,2⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F925

namespace Seven.GateStar.Bank

theorem r004042120 : AllLabels ⟨0,0,4⟩ ⟨0,4,2⟩ ⟨1,2,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs042F.fits Hubs120F.fits Hubs004N.sound Hubs042F.sound Hubs120F.sound true 2 Joint.F925.selected Joint.F925.complete

end Seven.GateStar.Bank
