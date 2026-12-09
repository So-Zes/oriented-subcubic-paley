module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs054FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1053

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs443F.chart Hubs054F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19b38d8694, 0x1943708a31, 0x16a2d4a839, 0x16dac0280a,
   0x1692510613, 0x183a18420a, 0x166ad4ee06, 0x1902543610,
   0x1502309400, 0x197c344214, 0x1831fca803, 0x1952e05e0b]

def area0 : Nat := 0xd7bbe3b53d14f4df7f5be54a57df12c35dfd63f4be52fffffff7b56e9cdb574900f73cd53f35ad6de737fd7b77fdf7f565

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x175311384a, 0x1953f578a3, 0x16e2288a0b, 0x199288ee1c,
   0x18a3a48c00, 0x1a72c0983b, 0x1903357843, 0x1943391400,
   0x1a2419dc03, 0x17cba51a0d, 0x14a9e0be21, 0x195488fe08]

def area1 : Nat := 0x6d550441844220bbec651a9aac6318468f2bffc004a9a9211a06ba9f4013fdffd7fcc3a96be1f3d73f5fe67fd45f8ffa99

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x18abcd2a14, 0x1589b8b045, 0x1a6c19604c, 0x17c9a48a0d,
   0x174a509413, 0x19fbf52a7f, 0x1802d4a805, 0x174ad49407,
   0x17b36d2014, 0x1912544e21, 0x1953c17821, 0x19cb9d1a00]

def area2 : Nat := 0x8425807dfe7b5b06d3741ed3e3f884a3359041b259f7cc9a6f35c806868880602119e6b05e5e786c1adef7ddc43

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x183b0c1401, 0x1a72c0280a, 0x19fbd84c0f, 0x14a8b84214,
   0x194234941f, 0x162234943e]

def area3 : Nat := 0x51871cbf08a90ac62ecaa0001101f08a082822ac0a908bdcb000020a0820000000000029a820a0000042000020a28a8000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F1053

namespace Seven.GateStar.Bank

theorem r004443054 : AllLabels ⟨0,0,4⟩ ⟨4,4,3⟩ ⟨0,5,4⟩ :=
  Masks.labels Hubs004N.fits Hubs443F.fits Hubs054F.fits Hubs004N.sound Hubs443F.sound Hubs054F.sound Joint.F1053.complete.read

end Seven.GateStar.Bank
