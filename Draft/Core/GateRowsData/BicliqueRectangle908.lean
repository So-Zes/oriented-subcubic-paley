module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs011FSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F908

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs011F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd3e1ec8519aca606, 0x666e4439702a00, 0x62cdd4ea008005, 0x648d6501909c3c,
   0xce23ae5601c8c814, 0x5bab2391704600, 0x6751667a1c8006, 0x6712b87a386426,
   0xd3e48c835898421b, 0x6630f79280e44e, 0x610dd43970540e, 0x682eb601909c39]

def area0 : Nat := 0xb62b5abfca628bff8f789be27f8bb8251c1fe2e183be0cd08ffa27a8ffa47a8ffa6fe92d27f89ff07b482a03fa8ff82788

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd49f2dc4e9142a00, 0x69f0f6b1ac6402, 0x69ec8601ac9c01, 0x674cf4ea00b803,
   0x610dd5021ca62d, 0xd1a1ed6601b86405, 0xc79ba9d4396c3806, 0xcea24c4439c06a2a,
   0x682d6601e49c0f, 0x666e4439703403, 0x5bab2391705205, 0xd3e56f2559ac4202]

def area1 : Nat := 0xc29f0a8d6bd5e8dda7ce9d30e088ff17409128342100001a0e22dd23760ee83ecafb833eac0000e08082fea7fa3fe26c03

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xc1daac0320f43606, 0xd3e490b641203c01, 0xcea2ccf6393c4e23, 0x62ccf389706e15,
   0x610dd438e45a06, 0x69f06642a8d62f, 0x5bab24299c8a2a, 0xd3e1f06791ac4014,
   0xd062507601b84810]

def area2 : Nat := 0x3003002300b500d00300000004209403000000800230038800180f23e5092e11886ac228022433f8120080004218000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F908

namespace Seven.GateStar.Bank

theorem r004011424 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs011F.fits Hubs424F.fits Hubs004N.sound Hubs011F.sound Hubs424F.sound true 2 Joint.F908.selected Joint.F908.complete

end Seven.GateStar.Bank
