module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs223FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2479

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs223F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6690a3f8d0461c, 0x665095aa482c0d, 0x6970c6ab04fe7e, 0x67f236526ca049,
   0x5fae73f1646c2e, 0x31078a54d222, 0x67b157635d7065, 0x664f969a249e40,
   0x694cd411a0a646, 0x30b652308a0c, 0x60cda4a200da4f, 0x602c75a9b02c10]

def area0 : Nat := 0x800c000430800009631afdcfc000043277ecb4e52fdbf83155904000841b57700003788ef840114c40000960000dd7f65f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x67efe69a350e2c, 0x32063af0de4a, 0x32a863558284, 0x33791ad4d825,
   0x6732074994c816, 0x59aa5319744c07, 0x34c7b1f09a11, 0x2fe78a94cc4c,
   0x3206f198a40d, 0x67ea7378d85824, 0x68ada3d9b46424, 0x2fe6f2651825]

def area1 : Nat := 0x21008020003bee0000ddc2100000c5b88c035780862180842201800004201080001a5561400000430850601c2442008128

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x34362a95225a, 0x6952b862448432, 0x694fc683254215, 0x62ad75c1703216,
   0x614ee3f934860c, 0x692cd3e1888a2b, 0x30674ac0be17, 0x2ff669988c24,
   0x33f6c2e0ca1a, 0x3178627cfe42, 0x310612d90634, 0x3377e325827f]

def area2 : Nat := 0x410908000000004100000000000000010c049000000009a800800008432a860002423148c0009cec00084a200304888a4

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x3378bb35827f, 0x640e96ea949e27, 0x66f2366aecfe1c, 0x68af96ba0c5827,
   0x604ce4a1404e16, 0x650a6379145816, 0x660e9419983416, 0x59cbd420d06424,
   0x5b69a3f90c822b, 0x66afe77a249e4e]

def area3 : Nat := 0x868d00500006110680200021800008004910001087868f416120c000000000000000980000000027000012640000208000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2479

namespace Seven.GateStar.Bank

theorem r034443223 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨2,2,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs223F.fits Hubs034N.sound Hubs443F.sound Hubs223F.sound true 0 Joint.F2479.selected Joint.F2479.complete

end Seven.GateStar.Bank
