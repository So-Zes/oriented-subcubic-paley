module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs434FSound
public import Draft.Core.GateRowsData.Hubs523FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1905

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs434F.chart Hubs523F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3348c384cc49, 0x6a0e656a30ec28, 0x6a718729e8521a, 0x30256a20f801,
   0x31162aa1243a, 0x3508c3953c73, 0x61ae53a0ec4204, 0x351853994688,
   0x6a3458d2f9580b, 0x353863944e21, 0x6a0ec569d00801, 0x64cd5632a0e83a]

def area0 : Nat := 0x3fff53700033bf0002e7ffdfd7f4fefff7ff9f6f7ffffffff0000f798268bfd06d7fffccf8dbde6ff3fdffffff73fdffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3458f35c1401, 0x318732b4ec5d, 0x6a70a829187624, 0x302569402802,
   0x2fe732b0ec5e, 0x31e608ec2c0a, 0x3468d37d7a3d, 0x3497eab0e660,
   0x34c70aa0ec01, 0x3508f314e860, 0x3378c3955066, 0x3506f2247a1e]

def area1 : Nat := 0x27a88280000ef8230bbfd1cf40e33efcb4f6fbafbf3aee4412f6c120caffd2790c4000f76fc73bbfe7d71beeb5ffb6ef79

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x62ec54f9d0763a]

def area2 : Nat := 0x4400000000000000000024c0600008096004400200440010000000000000000000000000000000000000000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,3,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,3,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1905

namespace Seven.GateStar.Bank

theorem r013434523 : AllLabels ⟨0,1,3⟩ ⟨4,3,4⟩ ⟨5,2,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs434F.fits Hubs523F.fits Hubs013N.sound Hubs434F.sound Hubs523F.sound true 0 Joint.F1905.selected Joint.F1905.complete

end Seven.GateStar.Bank
