module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs114FSound
public import Draft.Core.GateRowsData.Hubs543FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2566

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs543F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x616d4452086020, 0x2f851964a208, 0x3156a2911461, 0x3466a2dc6018,
   0x29b3297c5008, 0x32b7ebd1a820, 0x69a6a309043010, 0x3486e26d1451,
   0x3156d8d86020, 0x308591843016, 0x34e8ab0cf40e, 0x34663a190610]

def area0 : Nat := 0x17fe5bdfffffffdffdec35a640a09ffefffbffc1243ffc8830104a7da1b6fffb6fce6b625c5be5ff531977fd7bf77fd18515ff7ff5de75ff90bd7fb57fd5ff55d459744f500d55ed1cf97fe6db96ce4db1b5230b0d745fd96f7fffb9ef7ff390c61102827ffbffefff0490fff220c1cf2ff69fdbbfecff3fbc9df16f97fd4c65dff5efddff461457fdffd77995ae42f5dec47557fd5f516dd13d403557f47fe5ff9b6e5b3936c6d48c2c35d

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x336652183010, 0x34e8a280802e, 0x3368ac3596c3, 0x3458ab51868a,
   0x3367c1a8c228, 0x2da51a4c622f, 0x34e963117e82, 0x33563a290451,
   0x2dc4d9aca228, 0x3368ab0d1418, 0x34693188ba26, 0x32b6e28cc251]

def area1 : Nat := 0x31a2de89302d8893220a021296acaee7ffd5fe925effe803130c5af137cc2c33fcca237f055d812e537319ad7fb5fc000434d073024908d02180824516ddb02221cf33eedff00281b757fd5ff94575fdc43652b063c1ceeffe25c2fe225eedb99cdbdff2fbcf7d77fbdffbfffdfc44114b457d3dfccff3088fff112400004b8c66bdfef7f1dd50d365fc0ba402486242119fff77c000977c8fbbffc0005ffd2ed4ffc00044b530d00000ea

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x333843ad2480, 0x34551a086e28, 0x61abf268c0400e, 0x3156a2289c30,
   0x3466a26d1461, 0x3156e28cd461, 0x34c8aa8cc407, 0x33686a00c224,
   0x616ec63a086017, 0x3367eb711451, 0x2c44da44b251, 0x34e86bd1361c]

def area2 : Nat := 0x1ef10de16f831d57fc19e043604391cc47113da59e114210c87ec1b405c457f07d419600067ff1fb85b60b7c5ff9ff878f00000000000000000000000001de008009408600841290451d3ff4ff43e74ff83bc4eb02105b45bfd7ff43297fe02596d7000025a11c04fe02580000000000000200300035ff000247f96f81ac16d809a14aa52a02080404e7c1100a603d50a7d3ee01026f703ea69b9bd86ba9bdf4ffdbfd279d3fe26f19bc671

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x34e85b106008, 0x323519a85018, 0x3467c228d461, 0x33680b70d461,
   0x2c747228c251, 0x33359228602c, 0x333843705027, 0x2f659104600d,
   0x34e85b516630]

def area3 : Nat := 0x10dcb6e235d00e37f8c43503c6d302b87fb1dfc4a400004c31b4c42721346bf32dc0027bf9fffa29e098737c42a7b9e0a500819ee000001816fc9f7825ebf6a3bcaff05e084405e6dff5bf57ed30c5fff61154873ddc00021108d700008d621080000000000000000000000000000441109c84d10bc8930000e387bfca6a0001cc719adaff087c00029b8000002021f29fca6e220886921e4000211025900016fd5394c317bfd8454218823

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨5,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨5,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2566

namespace Seven.GateStar.Bank

theorem r034543114 : AllLabels ⟨0,3,4⟩ ⟨5,4,3⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs543F.fits Hubs114F.fits Hubs034N.sound Hubs543F.sound Hubs114F.sound true 1 Joint.F2566.selected Joint.F2566.complete

end Seven.GateStar.Bank
