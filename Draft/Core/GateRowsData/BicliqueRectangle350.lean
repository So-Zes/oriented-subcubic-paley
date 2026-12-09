module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs244FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F350

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs244F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x60ef57a1e85000, 0x64d1b84208b230, 0xd2e531659a481002, 0x5faec7228cca20,
   0x5a898491407220, 0xd21b8a231964822a, 0x67cec61a1ce210, 0xd5a00ec709d0c410,
   0x65d056e2ccce64, 0x652ec391bca208, 0x6973592c74f420, 0x5d893492088220]

def area0 : Nat := 0x14c210b0424000108450d142e50b146c12814c0000142400016961b2c411006b21d411548e40ad25c482901c0001ef700f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x62af4762ace408, 0x6ace44d9649210, 0x64cd7411909230, 0x65d0e76274b810,
   0x6ad3e5f278b210, 0x67cfd763918672, 0x606cc552487a20, 0x675055f2289220,
   0x69100762bc9210, 0x64d077a1e8b24e, 0xc15ccbb3e1242204, 0xcea4cfd723492c59]

def area1 : Nat := 0x124048a82640c846240c200a409a0100000442649f0208518239000b023218d0018182218c000000896500008830208080

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xd4a2caf522248208, 0x34e92b509220, 0x64c822c8401c0a, 0x5e8a1411188208,
   0x6ad1d6628d0449, 0xd1156923a0e86208, 0xcf9d8c8619c8ce55, 0xd35a8984920c9204,
   0xcba4aec4a9404002, 0x30d5da48a208, 0x34e6a2489220, 0x64ab84c1244004]

def area2 : Nat := 0x10940820000082108d0c0438400003690a311980000000082000042a04101402438651090019a0410250065076f0000104

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x65d0559a286e32, 0x5f6e46b9a89210, 0x68cf455a4ce428, 0x67cb3491649208,
   0x65b19732089210, 0x6a70c76290a208, 0x6911e609a89210, 0x5eacc64248a028,
   0x67d2c7eb912459, 0x66d1d49a484007, 0x68cdc51a4ce461, 0x69135652ec9208]

def area3 : Nat := 0x2400021d0414010804d0118064144804300250000040100508ca092c25e01c80096968923005083024848600000002433

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x69d016a2592420, 0x68ecc55a14c211, 0x68efd7a24c9227, 0xbe5d8933b1507420,
   0xc75c2c4511247420, 0xc01e8cc522286a15, 0xc357ebb288b41004, 0xbb9d8a2248d44001,
   0xcb9caba491245c06, 0xc19d8be409906c20, 0x1a3479465c1e8e45c08]

def area4 : Nat := 0x238020a0ac401000000095a4830000000000023690000000082000010406c00000618020000000002c000002000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F350

namespace Seven.GateStar.Bank

theorem r001140244 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨2,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs244F.fits Hubs001N.sound Hubs140F.sound Hubs244F.sound true 1 Joint.F350.selected Joint.F350.complete

end Seven.GateStar.Bank
