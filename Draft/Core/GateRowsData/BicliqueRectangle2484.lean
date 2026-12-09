module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs414FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2484

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x33679154380e, 0x2eb592388013, 0x32b75b516440, 0x3465da28f00e,
   0x34e592382c08, 0x179258f255, 0x32551984b007, 0x67b0875b18f432,
   0x2f87a200b208, 0x34695bc0d255, 0x33695bc93610, 0x3086191c4e20]

def area0 : Nat := 0x17f47be0fde52f97fc29b943c5fe8ffe5df1efe7bf1fee5ff2fbcfff96e456b77ff48f2dfffff9beddf777fcdef3efcfff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3337c2dd0008, 0x5fad4691e4f058, 0x30867a388e0d, 0x3367c208aa28,
   0x333763ad2810, 0x2f24b210fc55, 0x3335ba00a241, 0x33e92add040e,
   0x344823ad8e99]

def area1 : Nat := 0x631ac2799ad8eea11ef2f93decfbfbbbcde5bdeda7f39e8f7195440194fa19b000014b1b667ff96e619d105459d9dfe405

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2484

namespace Seven.GateStar.Bank

theorem r034443414 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs414F.fits Hubs034N.sound Hubs443F.sound Hubs414F.sound true 1 Joint.F2484.selected Joint.F2484.complete

end Seven.GateStar.Bank
