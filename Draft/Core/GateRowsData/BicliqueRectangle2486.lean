module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs424FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2486

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x690fa641ac3815, 0x610dd439701a08, 0x659016b2583807, 0xd2210dd4e9903016,
   0x674f86ea386428, 0xc59accc63a78c85c, 0x658a432138460e, 0x69f0f65b00d632,
   0x69101791542a0e, 0x69f0f6b300c83f, 0x67501759908e1f, 0x691016b21d0032]

def area0 : Nat := 0x63900000002deb00020185112440922b505b27249073dadff0002514945321351976522523d15fc4fd0df70ff53fdffd17

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x675086ea1d005c, 0x69f0f64300fc4e, 0x691206ea750e28, 0x69f0f64300d863,
   0x69f0f79290f44e, 0x675146eb313832, 0x699016b1545407, 0x6910151238641a,
   0x602d64ca005a1a, 0xd0a1ed61908c401b, 0xcce40ec6b200f416, 0xd3e02d2641e8c855]

def area1 : Nat := 0x100000000018c80282ee06201800ab00804bac08f86293cd0000000000096436908218ca46a41800b2c3eb4a200800b68

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x690f2358fc2a10, 0x690fd64300d646, 0x69f016b28d1832, 0x67508642750047,
   0x680c84ea2c9c33, 0x691016b2ec5408, 0x66f1675a8d3a64, 0x666d4642950e5c,
   0xccd90872711c5a19, 0xd3e1ef0522545015, 0xcf616ec6b275244e, 0xcde2ceb5f200c817]

def area2 : Nat := 0x23000002100000515abce336000aa501552292080021000010080001088000458a78494095d612187209d0a7849480

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x62cc8522388e0d, 0x6751667990b810, 0x602d63f1545420, 0x602db5224cc62a,
   0x68d0f73a90c84e, 0x5fed65b9aca415, 0x61ad64ca289c2a, 0x67b04642750e30,
   0x67520642913e80, 0x19a445e4ea371aca64e]

def area3 : Nat := 0x40040000001004000180000010104081004401105440050311350000000044000010058612504914250480521051349415

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2486

namespace Seven.GateStar.Bank

theorem r034443424 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs424F.fits Hubs034N.sound Hubs443F.sound Hubs424F.sound true 0 Joint.F2486.selected Joint.F2486.complete

end Seven.GateStar.Bank
