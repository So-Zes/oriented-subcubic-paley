module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs055FSound
public import Draft.Core.GateRowsData.Hubs140FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F332

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs055F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3267a2089239, 0x326763302008, 0x32e90bd0f459, 0x32e761944006,
   0x3569f415d8b3, 0x356933b10410, 0x2ab49a488208, 0x2f459aa4b217,
   0x65d258d3b0e602, 0x65ad763208923b, 0x626ad3b0b82008, 0x691053d1c4b204]

def area0 : Nat := 0x14d2208c02584e709f259f5b80004175842f8fc000b4b82081fd2e2aa414bee308cbc7bfec0000d801923c9c240b4bcbfc

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2f566248e459, 0x305651241005, 0x356763310410, 0x2f47624c9224,
   0x2d43d164a208, 0x2f43d1a8a210, 0x3529f3d9d892, 0x3357daed0049,
   0x355943b0de49, 0x344731e8b20f, 0x5eaa3411bc9232, 0x68cd76624d2464]

def area1 : Nat := 0x479220254279a4b08cd272d83c0b778e000159ca60425385600c2018c435000c107038cd37009c020000e18700c0946012

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2ec7224cf441, 0x325829644010, 0x2f576248f42e, 0x315499e84008,
   0x2cc411648c10, 0x326763852410, 0x3056facd1460, 0x32e95415e8ab,
   0x35682bd96659, 0x6a3295da20ec20, 0x65ee349a24ba31, 0x5cee5662085c10]

def area2 : Nat := 0x164286a8434290b0864c31fe6a6b871c21013880001d2452116d011c4011555100041004200000000441125059c50115ff

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x33e973d02008, 0x352971e8b22e, 0x3055d9e81004, 0x2a349a289220,
   0x5d8933b0e84002, 0x598af3d1848238]

def area3 : Nat := 0x242200004011081401908642250040010000000000008029aa20a00030cea08400120a2002421a86828a00082288000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F332

namespace Seven.GateStar.Bank

theorem r001140055 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨0,5,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs055F.fits Hubs001N.sound Hubs140F.sound Hubs055F.sound true 0 Joint.F332.selected Joint.F332.complete

end Seven.GateStar.Bank
