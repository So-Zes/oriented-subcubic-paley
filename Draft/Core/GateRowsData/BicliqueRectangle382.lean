module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs140FSound
public import Draft.Core.GateRowsData.Hubs541FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F382

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs541F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcfa44e5518e41808, 0xc55acae4ea30d60c, 0xc59e2c84aa287c32, 0x654f45c2a4b211,
   0xcbd6092321500803, 0x6a111631d09208, 0x691077a3b0ee02, 0xd219ca83a16c1808,
   0x6a695419285206, 0xd460ae96bab0a628, 0xd568cf63b184b208, 0x65ef853a310646]

def area0 : Nat := 0x10001aa002008a00054cb55b408a0228463100c00006b8022100008b00041ca14385830420403052410c10000830000401

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65f16661cc8c22, 0x674f674b087622, 0x655206a9f0a645, 0x6a2e95aa74940c,
   0x65f017cb84a811, 0xc3d46761e0ec440c, 0xd21b8a83a9d0a845, 0xca9cca1450ec5400,
   0xc7622f43a1541804, 0xc9a309d419748a3a, 0xcba34d556234de30, 0x69f2582b395883]

def area1 : Nat := 0x300408000c400101010082ac00114040000302003000050000040002668084021c0001204080024808044004200005196

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6a0ff729907211, 0x690ce4a1d0a839, 0x6812055a1c8a22, 0x69128772c0e80c,
   0x675328d2349411, 0x64d1d4a1e88222, 0x6a6f674a98d422, 0xcda2c73230c84415,
   0xd023cd4602aca001, 0xd41acc9418e83000, 0xd01ccc0531c8d402, 0xb712a83228d44e10]

def area2 : Nat := 0x5280300402008043804811441048020110052800010440080448120104000000001860000000000000002181081008000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xbe5ceab270a02200, 0xd41569b419d08c11, 0xd4634b3371409418, 0x6a53f7b1e8b222,
   0x6411c7a254f40c, 0x674ee4a0f44000, 0x63cf14aa0c6420, 0x6ad2a912d50e3d,
   0x5f2ee72291063a, 0x6a10773254620c, 0x5ece94f1ccb822, 0x640bb321282201]

def area3 : Nat := 0x4201060028000000800e04200020088000157800000200990c28000060918301092980c3d000000909840000000208

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x672b8468ec4001, 0x690ee55254e80c, 0x6a92a80b84a811, 0x632f6521dc7422,
   0x67d20883517422, 0x640dc642550645, 0x6812072af07604, 0x630f4521d09c0c,
   0x6a1016b1e87422, 0x655016a1f0b818, 0x6ad187eb847a11, 0xd01fae45d9d84420]

def area4 : Nat := 0x1840290200049020000001a000000000000000080000000002e00b0064000000004400000100110000000200000640100

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0xd19cee64a1642204, 0xc895a953b0300601, 0xd4dca9539194220c, 0xc192a8a288ec4404,
   0xca9b8b53c9d81802, 0xcbe2cdc4a96c7231, 0xcda00dc4da0c8a3b]

def area5 : Nat := 0x100000000100000000104000000500000000000000000810000000000000200000000008000000040a00000000020000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5)))

theorem complete : Covered exteriorArea :=
  ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F382

namespace Seven.GateStar.Bank

theorem r001140541 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨5,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs541F.fits Hubs001N.sound Hubs140F.sound Hubs541F.sound true 1 Joint.F382.selected Joint.F382.complete

end Seven.GateStar.Bank
