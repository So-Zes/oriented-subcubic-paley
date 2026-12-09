module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs115FSound
public import Draft.Core.GateRowsData.Hubs134FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F317

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs134F.chart Hubs115F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd5a8d1c72a8c0802, 0xd1a3afd548ec0801, 0xd49faab519d80401, 0x6a0da3a0f45422,
   0xcf63283309144004, 0x5ccab548f07601, 0x6a51d8caa4e63c, 0x636e6541e47403,
   0x6ad1c728ec0a02, 0x634e656a44a201, 0x6a6ea561a87a02, 0x6a108712a8e83d]

def area0 : Nat := 0x16d379a5435dc6100c6117c813191a0d8e616562da16f259616d26bb0007ccf121c0012da0639822dce716562da16f2082

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x637015520cec04, 0xd4a9d0e719bcd401, 0x63aa93b0ec0803, 0x6ace2512141801,
   0x6a72472ab87c02, 0x6a0e155aa8e63c, 0xce55887320ec4402, 0x350549d07a02,
   0x3518d3995805, 0x63ae3550f07601, 0x6a8ab3b1c47c02, 0x6ad1a56ab0ea3d]

def area1 : Nat := 0xa03b08aa26b84a94800c2082229ae12a5220000000208a01896db08a06611c004409c23fae29a4500148000094812985b4

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6891d6c8f02202, 0x6a519729d89201, 0x6ad1c702a07205, 0x6ad398d2b07a01,
   0xd521ec73b0e42e10, 0xd562aee3a8e84c1b, 0xd59d2e25ba0cb204, 0xd4202ae398b04e03,
   0xd4a531e642ad466e, 0x350712b8e63d, 0x6a31d8dab95a73, 0x554a83b0ec0600]

def area2 : Nat := 0x590104401408004281040105005441410925b8505000000010a409010444c0029840021a00001000860202841021a0209

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6ad1c719d4e83a, 0x6ad1972b88ea04, 0x646e5519d87604, 0x6a71c72a007802,
   0x638e5552487602, 0x6ab1e549c47628, 0x630e2541d07a05, 0x6a518722ace006,
   0x6a518539347206, 0x68f1c541c8d205, 0x6a0ff723495203, 0x636e6561801801]

def area3 : Nat := 0x53c453100124091290000d20052400000001080000400409016d030802584400ab818109241960000a0816c02490000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x6ab1a6f9cc4404, 0x6a8ae380ec0602, 0x5eae153a287404, 0xd458eac300ec5228,
   0x1aa3fd94a835988b24e]

def area4 : Nat := 0x14000200040000001409000800040040000000000000000300002080000000000020a04a40000008000000020a04a4000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F317

namespace Seven.GateStar.Bank

theorem r001134115 : AllLabels ⟨0,0,1⟩ ⟨1,3,4⟩ ⟨1,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs134F.fits Hubs115F.fits Hubs001N.sound Hubs134F.sound Hubs115F.sound true 2 Joint.F317.selected Joint.F317.complete

end Seven.GateStar.Bank
