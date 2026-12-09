module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs404FSound
public import Draft.Core.GateRowsData.Hubs445FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1881

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs404F.chart Hubs445F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6891c549d4e02f, 0x5e0ae388f0421e, 0x6ab00713815426, 0x3548db895275,
   0x6aae03a8f0360d, 0x5c6993f1d4b038, 0x3528cb8d5c3c, 0x6aae238960160a,
   0x69ae3712fcea38, 0x6aae0551601a0b, 0x636e3380f05e13, 0x3558e2a8e23e]

def area0 : Nat := 0x967e59f930e51717f85acdffe7cfd2965b7126d7dd9e3e597967e59f930e51717f85acd7fa7cfd2965b7126f5dd963e597

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6571c79bc15270, 0x6a91b3a8e03614, 0x632ea711302603, 0x69afd782a4e01f,
   0x6a91b711d49814, 0x3548e38d5a3e, 0x6aae0550f84c0a, 0x6631971930260d,
   0x67b2271289223e, 0x31b512447806, 0x6631971ab9208c]

def area1 : Nat := 0xa200050eb89ff2fce46786d86c397bcbba1d602060e68a9b00000050ca83fd2fcf24b47f4245cfbf9ff04692d70e6c009

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1881

namespace Seven.GateStar.Bank

theorem r013404445 : AllLabels ⟨0,1,3⟩ ⟨4,0,4⟩ ⟨4,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs404F.fits Hubs445F.fits Hubs013N.sound Hubs404F.sound Hubs445F.sound true 2 Joint.F1881.selected Joint.F1881.complete

end Seven.GateStar.Bank
