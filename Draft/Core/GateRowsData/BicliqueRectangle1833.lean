module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs315FSound
public import Draft.Core.GateRowsData.Hubs534FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1833

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs315F.chart Hubs534F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x14a9b8c408, 0x15d9dc5218, 0x17b14c6220, 0x19f4c9fab3,
   0x1a74e20abc, 0x1933109210, 0x1772e0f416, 0x1552482008,
   0x1972ccb414, 0x1929505a28, 0x17aa346821, 0x173a489214]

def area0 : Nat := 0xff993e6ac400be7ef9cbe3449fbf7bf5c1a1b6ffef9f78f0ddabd6abde306db756adeb066a7a9dfedf81037dd9d72e0d80b7fefdfc66cfdf7fbe48c3e37fa55eaf38001fd4fff6fc000bffd7fffe400007cd801f1a5e589ee22973d0b9f7755fff7f9e36e9b3b76eca3cfd56f5ff819f4ead7af1f0cdf335ef9f3968c6abdfaf583129bd8ffffe5800003f80d600bbf54bd78e006b91ab5cfd4b03fc07fe7ae78dbaa5fefd32cfff55ffffe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1aa3b04010, 0x1a3c549222, 0x193328920c, 0x1974957ea8,
   0x197c958228, 0x176248863a, 0x14da48400a, 0x19741d463b,
   0x17ebd0900f, 0x17624c9022, 0x15da303e0d, 0x19730cda54]

def area1 : Nat := 0x100857e976f8020d77127e6c01f2144bf9ee0200b8d76fc64435b66ef5fba0bc0edcbb74c00006a64abd2000355d7ff9f01fc180be65b80002c0592f1117f015e5dffe00823552d78a000085129e6a80800235cbd7d07af396c71e623d324b2b9b20413f84bdfc98adabc20c1a2c50d7a80024020adf8df6bcbf412568000f348a0000000000416f7f1800036ab6af000146b5dfa8ebb1e7b80b6995cefe0000000000000023d794b63cf3

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a2ba46220, 0x19fbd0a82c, 0x1a9c15661f, 0x1762488c44,
   0x18926d2446, 0x1799246a20, 0x18d1648c18, 0x34e7a9d8863f,
   0x19f3b8601a, 0x1782489008, 0x181bd1607a, 0x176318fa10]

def area2 : Nat := 0x1a3b5e977eba3b66af7b00ed99f3d7815bbe0367ead2834e401725ec61a0a2926a763b7ad1fb81011d1024cd92b800b1a45fff4e961af000bdaf03880c0410102080008ed889d8c02b476e058637ea80d1fef4b18de865bb5bedf00c77af829d7a0a35ea16b974000b9f2b5efc010a350051af4787ad2a1479804286a8183c51b000b40005c028d7a802e5c00010f8028ff80426400000011c0eb5a8d1e6038f7ba5feff47c72feaffff80

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x173b0c8610, 0x186b351808, 0x17a2cc7a0f, 0x19fcca0ab5,
   0x197489869c, 0x1929dcb221, 0x1901dcb227, 0x19c455ce49,
   0x14a2489420, 0x17ab352278, 0x1a33a0f40b, 0x1a71fc8c20]

def area3 : Nat := 0xff97d7fc9b2a7e34c1efe500badf01f6f10edae74acf314526fbc05e1c732eef58abca020a4e111a448043bd100fff9c80fffb5619003919d8e3c80180007f004804c01b8162de28002117c07cbc23b7f3e82bec5001b72fdd8247fedb97270db57a4379699dd77ea14535c8c1bf1107fffd7ae3e5b873779f2b303877bfcffffa034005b49ddc0241b6c325fe8f0e8762806901d7fbb4603f97e1cc0d602c80805e3472f00df97f763a7fe

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x19f4c9faa8, 0x1741244004, 0x1762489001, 0x336731e8421f]

def area4 : Nat := 0x88040800b23744863b00ed03a200100070001468c100166c092006801b000002742012d00080014005489d0000e002200000000000000019000000100000000000008c0009cac02b40e88004001c00000000000000003000000000000000040000200e80014c84b00b002b000018000000b2012c001006a88096004001400003000000164425807a00d53212c00c00ac0000000000000004b000001a0000000900004000000180044000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,1,5⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,1,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1833

namespace Seven.GateStar.Bank

theorem r013315534 : AllLabels ⟨0,1,3⟩ ⟨3,1,5⟩ ⟨5,3,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs315F.fits Hubs534F.fits Hubs013N.sound Hubs315F.sound Hubs534F.sound true 2 Joint.F1833.selected Joint.F1833.complete

end Seven.GateStar.Bank
