module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs114FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2660

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs443F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨7,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x33a8ab511461, 0x3366e274d461, 0x34f8ab51868a, 0x34d519a8a22f,
   0x3396e2fca228, 0x3156a2289c30, 0x3244da38a228, 0x34e8736d3651,
   0x688fd6a1445e0b, 0x2a3401a0aa1b, 0x3156a2811430, 0x3045f944501b]

def area0 : Nat := 0x1ffcdba13fc1de8ef85ffbffe5ff17bedff9ffefff3ffcfff1ffc9ba173c1de8ef85ffbffe1ff17bedff9ffefff3ffcfff17d6dff16f01de8a684d7affe5ff03badff9ffefff37fcdff1ffcdba17fc5df9efc5ffbffe5ff17bedff9ffefff3ffcfff0534dba17f05df169c56b37fc5fb17bc9ff17f4def37fcdff17f4dba17f05df169c4d727fc5fb17b8dff17f4dff37fcdff0516dff16f05df9a6c56bbffe5ff17be9fb9ffefef37fcdff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3467eb506430, 0x3466a26d1461, 0x2dc4da28a22f, 0x2fb4da00aa2f,
   0x34d8aa8d141b, 0x3468030d0c18, 0x2fb5f954680b, 0x32b6e28cc251,
   0x3467c228d461, 0x34a8a421a861, 0x33185b506026, 0x3458ab51868a]

def area1 : Nat := 0xbf02bb0eec82b75e419b16fabff47fd7ff5dec7be3fecbff0bf02bb1bedc2f70bc5ff12f8edb5ffd67f5be86be39bdaff1bf42bb15adc2f75fc19a12fad7b57bd7ff5dec7be3dbdfff0bf023804a00000000108000200905b43f709a032c0dac3f43bfc2bb2eec00035ac5ff16fa3df37fc7ff1fe87be3fecfff3bfc2bb3dadc2f70bc19a12fae4b6fbd7ff59e87be3dbdfff3bfc2bb3dac00e65ec5ff12fa77b7ffd7ff5fe47be3dacfff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3364e9a8c218, 0x3465c9a8aa30, 0x3247928ca218, 0x3328ab510c30]

def area2 : Nat := 0x47fc8bb026842007a848700001fb42f4d7857fccff47fd9fb0000eff0bf8000000000000006fe0b2080a12ecebf0aeceab47fc8bb026800007a800000001ba427497847fc8bb467d9fb00008bb02680000000000000009a022080800e48bb026c88a00008bb02680000000000000009a022080800e48bb026c88a00006ff0bb0420000048700006ff0bb0422124c6d70bb862b0000000000000000000000000000000000000000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨4,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨4,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2660

namespace Seven.GateStar.Bank

theorem r035443114 : AllLabels ⟨0,3,5⟩ ⟨4,4,3⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs443F.fits Hubs114F.fits Hubs035N.sound Hubs443F.sound Hubs114F.sound true 1 Joint.F2660.selected Joint.F2660.complete

end Seven.GateStar.Bank
