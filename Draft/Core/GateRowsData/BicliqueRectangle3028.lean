module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs413FSound
public import Draft.Core.GateRowsData.Hubs445FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3028

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs413F.chart Hubs445F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6ad398e3b9c4a2, 0x5d4b2571c83e00, 0x657248cb912272, 0x63a7e1f8e41c06,
   0x3568eaace239, 0x3568db915600, 0x3518d38cea3e, 0x6acea3a8e43807,
   0x6a4fa75385443c, 0xd35e2861f8983611, 0x3568eb90ea03, 0x632e267a91224c]

def area0 : Nat := 0xbe2b98b9c21b4b861bbcafe2718fcf2e9ce6f3ed8ade27fcb1004000924628ab62f78bde2669bda6f709da277091c6478b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3568eaa4e431, 0x356559c87c00, 0x6ab33721301a00, 0x6ace2521e0e436,
   0x6ad143a8e4460e, 0x63ae3501c83815, 0x319722ace461, 0x602ca559c4b039,
   0x672f65fa64941f, 0x6591d85bc10c3c, 0x31b7228c7200, 0x31d71aac7206]

def area1 : Nat := 0x7f11fb4fa6db8cf7bbcc100027be5e735c5ffd8cf14f79bec774a7225c411040000000fd8c610ce59043561a6a35fd4202

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3568e390e439, 0x3568e9c87205, 0x6911d78390ca3c, 0x6893a8e280e24d,
   0x67519722a92c91, 0x5c8ab488f8380e, 0x63af470a54e23c, 0x690ea55244803c,
   0x6a90175200e24c, 0x672e4558f85407, 0x63ae36224ce44c, 0x6a8ea501c47236]

def area2 : Nat := 0x9384a201c60408d68400063089b00ee21a81a86eaa5b641284422189c227e0d0002400d827189f82b48dd513f49982f909

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6ad1c559c49c31]

def area3 : Nat := 0x820800000000001000000000100040004000001000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨4,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨4,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F3028

namespace Seven.GateStar.Bank

theorem r133413445 : AllLabels ⟨1,3,3⟩ ⟨4,1,3⟩ ⟨4,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs413F.fits Hubs445F.fits Hubs133N.sound Hubs413F.sound Hubs445F.sound true 1 Joint.F3028.selected Joint.F3028.complete

end Seven.GateStar.Bank
