module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs024FSound
public import Draft.Core.GateRowsData.Hubs233NSound
public import Draft.Core.GateRowsData.Hubs334FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3223

def table : Masks.Tables := Masks.Tables.stored Hubs233N.chart Hubs334F.chart Hubs024F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x10a466a80a, 0x10c2aa3214, 0x1002e2a80a, 0x1223451ab8,
   0x164a12a846, 0x1409296a8c, 0x100ae2a80a, 0x1104fd7014,
   0x10015aa80a, 0x1222d6a846, 0x130ad60c46, 0x1702560c46]

def area0 : Nat := 0x218021309b4009495d27ffbf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1004815421, 0x112d504446, 0x12ed2c2246, 0x106255e246,
   0x1003c63214, 0x1001695421, 0x1001f2a80a, 0x100555780a,
   0x10046e8014, 0x1002ba4421, 0x1003bd5421, 0x1001ee3214]

def area1 : Nat := 0x2c46c4d2f3d5872f773d78000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x103af1e27c, 0x179af20c46, 0x12ed2e0c46, 0x12a9c2a80a,
   0x10e488f85a, 0x1001d5c65a, 0x12a8e15421, 0x119b823214,
   0x10095aa80a, 0x1011ee3214, 0x1043c4b421, 0x1454c96a8c]

def area2 : Nat := 0x1fedbfbfae3efbedaf36b0f68

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F3223

namespace Seven.GateStar.Bank

theorem r233334024 : AllLabels ⟨2,3,3⟩ ⟨3,3,4⟩ ⟨0,2,4⟩ :=
  Masks.labels Hubs233N.fits Hubs334F.fits Hubs024F.fits Hubs233N.sound Hubs334F.sound Hubs024F.sound Joint.F3223.complete.read

end Seven.GateStar.Bank
