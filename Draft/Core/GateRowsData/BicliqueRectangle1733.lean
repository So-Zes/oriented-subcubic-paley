module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs022FSound
public import Draft.Core.GateRowsData.Hubs134FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1733

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs134F.chart Hubs022F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2ec501243e02, 0x30d7aa484008, 0x2fd7a28cf459, 0x2ec4914c1004,
   0x35098b6d6659, 0x3057a2a1126e, 0x32e9041576ac, 0x6a6f0429f4200c,
   0x6a91e6a2b52636, 0x2ec61a4c2008, 0x3467a28cf459, 0x3467ebd0f459]

def area0 : Nat := 0x17f07ab184d9ce54b4dc77ff833b373d00617b4ddc54f8413b6d651b965e7cf325c697bda45b79678442025a41a0646597

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x31e248802008, 0x32e82accf421, 0x318491241001, 0x32e852cd162c,
   0x2ad490802008, 0x6a718100401005, 0x6a0ad100401006, 0x33e82bd14659,
   0x34e311244010, 0x32675248e849, 0x325692cc903b, 0x3506d3556659]

def area1 : Nat := 0x36deabada64bcb56df84381e848b4b26dfb64de05a92f432822d893884f584ea6b98cbc52c10c88650e70000b4980b8896

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x32573b4d663b, 0x32e82acc1e0b, 0x68d253d164780a, 0x620f86210c4008,
   0x65d258ab64e048, 0x32e82b797a27, 0x2ec499247430, 0x350569d01006,
   0x353599f4b214, 0x355629244010, 0x34385240b21e, 0x31e78384e849]

def area2 : Nat := 0x15009280c64cce141c15dc1ac39b15344020085159104008a15f0196487000814993481bb4006000036854e40961054008

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨1,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨1,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1733

namespace Seven.GateStar.Bank

theorem r013134022 : AllLabels ⟨0,1,3⟩ ⟨1,3,4⟩ ⟨0,2,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs134F.fits Hubs022F.fits Hubs013N.sound Hubs134F.sound Hubs022F.sound true 2 Joint.F1733.selected Joint.F1733.complete

end Seven.GateStar.Bank
