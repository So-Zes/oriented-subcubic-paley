module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs113FSound
public import Draft.Core.GateRowsData.Hubs154FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F228

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs113F.chart Hubs154F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc65c496228f81806, 0x68ef24298c9a11, 0x654b9401c45c1a, 0x65f1b841746a1c,
   0x69ae96aaf8a61a, 0x640fd6a3391453, 0xbb9c2e04d9e48a26, 0x666d659238e255,
   0x68d065c234ce37, 0x6a5464da145c11, 0x6a908319184c22, 0x6671b8aa54e25b]

def area0 : Nat := 0xf625109f60ed83aa2ad8af728b00b60668a8e2a58884277894208d0290047802e28508f30a3085c0638a04204820208500

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd19d2be3707c220d, 0x5e4b95514c6c0c, 0x649196ab28f222, 0xc55d6aa318842205,
   0xc559c773a1c0aa2f, 0xcea2a8e2a0501e0c, 0xc39468d2987c260c, 0x5f4f271a14de45,
   0x6970b3714c942d, 0x683208a3a54837, 0x6592074a8ca20c, 0x68d3d80bc8aa11]

def area1 : Nat := 0x8827e436b28400bc24288020bfcb0000000be240000208000f62b887a20cd861807185b4188820611ca5b807105b42c982

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x69afd6a2444413, 0x66cf24e91c3814, 0x5e4e35c1b88a36, 0x610f1672b91453,
   0x68cc7469e4b411, 0x68cee54a28c611, 0x664fb6aafd1a5a, 0xd1de4ee4a1e4c458,
   0x68cff4a214d245, 0x5b8b8519b8a245, 0x68cf03f18c5011, 0x6a4ff75a509a45]

def area2 : Nat := 0x88288822008f2bed325898c20000969cb48800b1099c28802820b98aad2260809200088a20649ed2000002080000002008

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x690f25ba8cf20c, 0x5f4f06e2c88a23, 0x646fd521e4aa22, 0x67515471544207,
   0x68894451348a0a, 0x6a4ff4ea148a16, 0x62cf15baa88a0c, 0x610ea5f99c9422,
   0xd01e495289004403, 0xd2e40c72887c2206, 0xd2248b8391287839]

def area3 : Nat := 0x882400020006000807501b20ca00842260188248820000000900d5022001483000000210058003489401000b5089005001

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F228

namespace Seven.GateStar.Bank

theorem r001113154 : AllLabels ⟨0,0,1⟩ ⟨1,1,3⟩ ⟨1,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs113F.fits Hubs154F.fits Hubs001N.sound Hubs113F.sound Hubs154F.sound true 1 Joint.F228.selected Joint.F228.complete

end Seven.GateStar.Bank
