module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs240FSound
public import Draft.Core.GateRowsData.Hubs342FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F493

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs240F.chart Hubs342F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab5499c75, 0x1ab551ece2, 0x1ab54a383d, 0x18cb20f275,
   0xd51ca02, 0xc71c473, 0x18db99c40c, 0x18e38cb245,
   0x1aa9cce222, 0x1aa190aa3e, 0x1aa2a8e671, 0x170b80ea04]

def area0 : Nat := 0x17d0a6016d1ff71ff9ff67fff7bf4010ffcfffe7beffffffed6ff90d0423fff9ffd7fffffe29a0218086fbff7bffffdfff9ffceb7431bff79afffffffff55d7b5d5ff7ffd6535fdffffcc37b6d65a7fef190776d3ff45f429805b47fdc7fe7fd9fff9efd0043ff0fff9efbffffffa5bf6000108fffe7ff5ffffff8a680860219effdeffbfe7ffe7ff3add0c6ffde6bffffffff8575ed757fdfff594d7f7fffc3086da5969bfbc6415da4ffd

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd55c403, 0x172ab02206, 0x1aab98e232, 0x154a0cf43e,
   0x1a9470e471, 0x1aad419caa, 0x11e87c0c01, 0x1a99d40c02,
   0x191c6d7005, 0xc715c73, 0x183b8c0c01, 0x1aac712477]

def area1 : Nat := 0xc6fc0008a68ffcf5fffffbff8002631a2fa3ffe430fbfdfffc434000e0acb68c437f7dd5f710de33b2de273310fe77face80018c6a08cc2480098e6f39e002c927eff710d0415dfe42380040008005f7971c5f71e7be0b2c97badefddb77efffeffe000b632effbffebcc9d7e16db10dc03780f401710dddf757dfdbf10dff7c9ccc43ffffeb32c07001b96f1092f37208bc67994f25bfbffe72d9cff7f908e6414102e4355c7659fdff9cf

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x18db95c002, 0x13a1507c02, 0x3559e47a3906, 0xd50ec03,
   0xd5634ac, 0xd48e83d, 0x1a9d49ec3c, 0x1398340a02,
   0x1729e0e870, 0x190388ec0c]

def area2 : Nat := 0x86e35bd000343110c057000025bfd6f18bcb2e4000a6e0000c6f749d24334bd00035bd41075ef63398cef3ba52f94bd8ceb4be421a00ecbb0000d26222f4c3e30d840e30e643f95c083f3efcfbb08fcfb990e5bb222d0d445a1d7577f000477f1846607800071d9e7e25c1f7f2fdc090505793f7ffdfff77f5fffe038000e13bc6e2111896411bc9f1087caf7bfd6517199eff00010417ffde535945fdf59440980082b6b10e4b693fe4b69

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨2,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨2,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F493

namespace Seven.GateStar.Bank

theorem r001240342 : AllLabels ⟨0,0,1⟩ ⟨2,4,0⟩ ⟨3,4,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs240F.fits Hubs342F.fits Hubs001N.sound Hubs240F.sound Hubs342F.sound true 0 Joint.F493.selected Joint.F493.complete

end Seven.GateStar.Bank
