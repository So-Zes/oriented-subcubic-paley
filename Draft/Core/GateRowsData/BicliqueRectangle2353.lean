module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs213FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2353

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs213F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x34e469e83010, 0x197415d8b3, 0x1a149598a4, 0x1974592441,
   0x32b661e84017, 0x336951e8ba4e, 0x326883f1acbb, 0x30d7a3a46020,
   0x3174599c8208, 0x33e92b9d96bb, 0x182bb10447, 0x32e95248d428]

def area0 : Nat := 0xff2e4b2d633feff00fdafff2d6c198837dffffe240ffff6c9f12c200a5abfefb00fd4ffca7fcf1083799ffe7c87fa5fce10d028b2586577909016512da1741000350cedb0240cf31b290f12ab22e29ae60900bcc2f22c0b9088580b4aac13b6de1910202620db4fef78803efb4622c0b080284affbac0bf59ff2dfe3c420de67739fa3ffff7de4200a08961159c76d8df66db1040000010001280001fadfde4184aa8828a6318080ef57bd5

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x19f4054282, 0x3337cb68f441, 0x1933d10459, 0x308643196492,
   0x1973b0c850, 0x30c7c3b8d659, 0x2c83d1642e10, 0x666c83d1982009,
   0x34873b214291, 0x19f3d598bb, 0x2de63a7d0410, 0x2f4649a08208]

def area1 : Nat := 0xeb4aac600030140003ad096c12406b10000635800002000906789dfa0001e5600008985d5149216c0000514000012885b00b6bac60003adc000228a8e181e05140000104000055c03c0668a7860002bfa00039f0965bbdeab68120ca78000ff53cae4b410c6ad8304e40115e0efdd8e2fb39b604019004ae3abee3ee3d9e0003ffe2001470124a2dcaa682418a79650f9abe7e158375e168371c00037eedd3cdb48ee8080feb85943750596

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x19d3ad7c6b, 0x3087a251045d, 0x34c88245042a, 0x3367a331669b,
   0x34287bd998c0, 0x3087a3211c4e, 0x34c933c17608, 0x328662c91259,
   0x31667964922c, 0x33384190c649, 0x32c6b354f454, 0x34280ba88c32]

def area2 : Nat := 0xa00408400028038016008ce3d1824804090c25300dc027acf629892800028c1c414820a6a84021a64400125e001d027fde2003f2d0080ada0003f29fcfec222cb05b026c81002ca2d3a0a288cc9002e9b920400012780008200184861c084863c000000161406101844411385514000002408026111844e43985400010040008000ba9100284100009250003e959ee47ad1e540000100c61f9c7671338767500008e4808227480a02ae81b4

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x305641a84818, 0x1a524cf410, 0x1a43f17641, 0x3087a250ca20,
   0x33a7a3b10016, 0x2f44320c2a11, 0x3409d3ad3a92, 0x32e762482408,
   0x17abc8b208, 0x1a79948220, 0x16a990aa15, 0x1872751c4e]

def area3 : Nat := 0x80020929087119000358bd4851e4400e4214240000ca6f925288880000008400000a022080592580442059440007f4ff31084869100022920002e130001c920c22c214c04000c62d924028979100002900001ec3c08611cd941dd2e738f4c0042f496955650db4b2df60112c20001c96fb4bed26f6f9cc7b4f1095040590164040461110401903fdc8809650ce73f4c5940b480000410594394cc4345100d20d96094029a7b4c1847a4c080

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x32564a90d668, 0x688ec62a1c5c08]

def area4 : Nat := 0x84000210c00020040000000000000062100005000000000000000000000001804000000000000001000000100000000000840002508000350c0000000000000000000009420000000008400000000000004000000000000000000000000000000000000000000000000804008000000000000000000000000000000000000000001081ce06380000000000000080204201ce0000000000000001000860000000000000000000000298

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨2,1,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨2,1,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2353

namespace Seven.GateStar.Bank

theorem r034213111 : AllLabels ⟨0,3,4⟩ ⟨2,1,3⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs213F.fits Hubs111F.fits Hubs034N.sound Hubs213F.sound Hubs111F.sound true 0 Joint.F2353.selected Joint.F2353.complete

end Seven.GateStar.Bank
