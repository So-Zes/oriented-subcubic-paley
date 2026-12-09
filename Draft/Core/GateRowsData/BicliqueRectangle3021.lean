module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs344FSound
public import Draft.Core.GateRowsData.Hubs523FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3021

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs344F.chart Hubs523F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6591d541d0823a, 0x3336eaf52402, 0x30a70a590040, 0x33e7327ce402,
   0x349843b0b804, 0x3508c2a0e852, 0x64aac379800401, 0x6ad1870b312c3a,
   0x659254e9d0e440, 0x337853b0fc02, 0x3175e9c87a04, 0x3437f33d5a74]

def area0 : Nat := 0x25ac4d7dbec441556e54f00017ff95add7b252e18796ae545065608f4738813202bc3f94dedded67ed7e72bfd7fd7fe9df

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2e6601687a27, 0x3497d33ce840, 0x32c67af5003a, 0x310399781c04,
   0x35089b28e83a, 0x3348c379045e, 0x317390f45c16, 0x674fa723857680,
   0x32550a2c7a20, 0x337853d5c26c, 0x67d1a6f9400801, 0x67d1667a587439]

def area1 : Nat := 0x42587790c2036a020025814743000de84b14b6c77d024876990ae53d99cd149d7fc7dc0ce25b74f535fbdff34fd98cd567

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x69ef262ac82804, 0x31870a00e836, 0x3438f295003a, 0x33e7e398bc10,
   0x34282b747a04, 0x6a2d75da200802, 0x62cd85da08943a, 0x63473228f47219]

def area2 : Nat := 0x10440000092296000008022a8af482d459510440882308282034800000024ae0002423125000090a8494020a4b3010808f

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨3,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨3,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F3021

namespace Seven.GateStar.Bank

theorem r133344523 : AllLabels ⟨1,3,3⟩ ⟨3,4,4⟩ ⟨5,2,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs344F.fits Hubs523F.fits Hubs133N.sound Hubs344F.sound Hubs523F.sound true 2 Joint.F3021.selected Joint.F3021.complete

end Seven.GateStar.Bank
