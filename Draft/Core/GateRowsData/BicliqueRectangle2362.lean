module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs344FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2362

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs344F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x61ef1321547e0e, 0xd22029b4610c460e, 0x697206eac8d647, 0xbe5628e451604013,
   0x675014a238801a, 0x67b157c291185a, 0xcc9acb03c1603e18, 0x69b0c78a58fe1b,
   0x590c05b990860c, 0x67f0875af90e4e, 0x6511675a91002d, 0x690f2671f0ba43]

def area0 : Nat := 0xc23000218d431a5be88280c296fa39f437adbffbbc9070000090000269200039fe1cc20900000000a3c904c1ce3bfe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x658ff64300b41c, 0x5b4cd5220cf25a, 0x5e07f2610c300c, 0x640e96f2c49413,
   0x690f967a748e29, 0x654e7619fc3015, 0x5f2cf5e2910640, 0xcd20295461542210,
   0xcbe0cf03c138600d, 0x68f0f78a58c80e, 0x656cd5b918380c, 0x60ecf4a20cac0d]

def area1 : Nat := 0x4944000000065000000007390000194167100c1cf46944211329896880343684001210211836819818446ff2008b2bff6d

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x62c94472188a28, 0x689338ab21708d, 0x66507782504a1a, 0x65106581605a19,
   0xc1de0b5359605013, 0xd21f2cf5c2d11c18, 0xcfe0cf45919c9c18, 0xd0e028c4310c3007,
   0xca240dd5221c5212, 0xcd216fa73a552251, 0x646e74c9fc440e, 0x67501783ad288e]

def area2 : Nat := 0x12c988644052c914c108643035bf0c20da216c75ac0000000000125000004008821040000125010000000001040

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x664ff6b2dd0637, 0x67b066729cce4e, 0x62a954610c460c, 0x67af86b2307e22,
   0x69f0f73a90c84e, 0x681208a3a52845, 0x656ff7a3c4fe54, 0x656ff781e0b408,
   0x65ef95a9e05629, 0x68ccd468dc2a11, 0x69d156b269328c, 0xd222acd521185407]

def area3 : Nat := 0x212000000002280000800000000028a00002120008418104021811040000d0d00018534400800243112401450016100934

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xcfd288e2c9442612, 0xba59c7f3e10c6008, 0xc81bab551a1c3013, 0xd222aa435918540c]

def area4 : Nat := 0x24900004000124008190044100000000000000000000000000000024400000000b000000800240000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨3,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨3,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2362

namespace Seven.GateStar.Bank

theorem r034344124 : AllLabels ⟨0,3,4⟩ ⟨3,4,4⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs344F.fits Hubs124F.fits Hubs034N.sound Hubs344F.sound Hubs124F.sound true 1 Joint.F2362.selected Joint.F2362.complete

end Seven.GateStar.Bank
