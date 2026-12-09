module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs250FSound
public import Draft.Core.GateRowsData.Hubs344FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2369

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs344F.chart Hubs250F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x32c791e4aa0e, 0x30875a38a216, 0x666eb401148030, 0x5f4f67926caa1c,
   0x610dc5e2490061, 0x5e2a13c954620e, 0x6570875a383e09, 0x656cf5bac8b024,
   0x66cf03c1543807, 0x68c9635128400e, 0x658fd793a4aa20, 0x5d6a44aa390047]

def area0 : Nat := 0x882800000033ef0003dfdf3f99caedb71ca77e34ffdfbc381886821040334e7908fc7b6119405d30f252f9ef0defafbcff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x69efa7aa8d1818, 0x33175a38801f, 0x62af03c9601c07, 0x62af967a646028,
   0x5aac04520c6a1c, 0x34b591908e13, 0x6670875b390461, 0x5e49b3c160380e,
   0x34f91a58f253, 0x59eb83c0dc3e09, 0x691047c2388030, 0x690fa7490c2007]

def area1 : Nat := 0x60398450000c110000804ceed201000349baa6c28a6ff5c170000000000073c030039c9cf80000a527360630514842011e

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x30875a651447, 0x328843ad1647, 0x2f96f2c91c47, 0x34780a58b00e,
   0x301772dcc81c, 0x3477fbacf037, 0x2ff7829cce47, 0x34763a9d1c58,
   0x68ce7519387e07, 0x5f8f03f9e4aa0e, 0x640c7401603a13, 0x68cfa6cadc200e]

def area2 : Nat := 0x900820010212a03d02ee0000460039a7fe0bf0aaa0bd206ad8240000002a230000000b00e002000000050048024966e3b

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x5e2a3371549428]

def area3 : Nat := 0x240000000009000000900000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨3,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨3,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2369

namespace Seven.GateStar.Bank

theorem r034344250 : AllLabels ⟨0,3,4⟩ ⟨3,4,4⟩ ⟨2,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs344F.fits Hubs250F.fits Hubs034N.sound Hubs344F.sound Hubs250F.sound true 1 Joint.F2369.selected Joint.F2369.complete

end Seven.GateStar.Bank
