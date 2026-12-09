module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs045FSound
public import Draft.Core.GateRowsData.Hubs210FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F940

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs045F.chart Hubs210F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19cc74c653, 0xb90e439, 0x18a319566e, 0xc755672,
   0x143988a200, 0xd19faa3, 0x1a7455c803, 0x18f3710a61,
   0x1ab3f5aa7d, 0x1a8c4988ab, 0x1a74554617, 0x19d2991439]

def area0 : Nat := 0xff7bedf77ffbf63defb3492fc001d2002a2d1f8f7fffffdff4200080131f076005ebfdfffffff31fce7ffff8159fe135fefe7bde7f79fffffcd7b79fff9effff7c6fffff8d5efdf267e7df9d7f7fffbd107fe6efb35ff9afbec6ffef00a598c0248500d1fdebeffd7ffffffafb75efe6060a3c701df97f63dffcbeaefbcfc41bfc8c04ff41c7b3fb3ffdfdb3afdf9f6681abd6fbfffa8feffddded7ee96b836f3a7ffffbf7dffffffefff97

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x19b479b464, 0x172228c20b, 0x186a207214, 0x19c475c871,
   0x16a0d46229, 0x1a9a6d1232, 0x1a2c59b872, 0x1a32ace663,
   0x18ab215a5d, 0x18eb90dc3b, 0x1ab18c7204, 0xb90f861]

def area1 : Nat := 0x63ff6a85e036d91002d85b365b2db339b80ffdf00069df3a7c4000564b1f73f3e6fc3385ffb65c7cb040cfaf38185be0ffefb7ebdef83fb6e983b348ddbd9a53e55fbffdcf9bfc0635f6fffddefe03f7ffab7df7bffcde701bd59b28004511a1bbb9001405f0f457f4da03fffdfbc00001bd7c7cdda316de62bfeee01472bfff380ba02bc2ef9fa2100a3ef4fadf680fbfffd7351804f176df7689db44c9f380c7013ffaf5603791cfdfbd7

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a6bfdc8a7, 0x18d370e429, 0x1a3a8c7208, 0xd58e439,
   0xb915639, 0xd5a3aab, 0xbe58672, 0x19b4346a02,
   0x16a1683405, 0x16a0e45201, 0xaace400, 0xbc51439]

def area2 : Nat := 0xeffc20477533be7f3f700fdec028d7ba5c1de98180883a88340e8080f2e7d80d794081bba77fffd3bfe8fe78d4fdd17dfd4c850855b075fbfe6a07ef7ef07f9201cdddf3dfdefed1e3fcdeff6e6f037b036542077aa5dfffe95cf3d042edf9c02e08faa3fceffaff9100d0015008703a8203cb9f6e7fff7207fff5dfaecec031f445136f41f7f7a34caa1ef5fae3d794183b78f1fff98536fdd17bff780fb379fabb3bec3d444fbf4a57da8

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1954347203]

def area3 : Nat := 0xfe80000fe03f8b0000000000118000010804000000000000040080004003000000000000000000000000000c080000000046000004201020040002001834000003400f0200000000000460000046031b30000027008c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,4,5⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,4,5⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F940

namespace Seven.GateStar.Bank

theorem r004045210 : AllLabels ⟨0,0,4⟩ ⟨0,4,5⟩ ⟨2,1,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs045F.fits Hubs210F.fits Hubs004N.sound Hubs045F.sound Hubs210F.sound true 1 Joint.F940.selected Joint.F940.complete

end Seven.GateStar.Bank
