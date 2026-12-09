module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs444FSound
public import Draft.Core.GateRowsData.Hubs504FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1923

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs504F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x336753805018, 0x315260e06018, 0x34e3f1c4a231, 0x3468dc11469b,
   0x3156c9c4501e, 0x16a2b8d451, 0x1a334d5c38, 0x3538abe1341b,
   0x186b81468a, 0x3399a3855c28, 0x1a3409508a, 0x3549b4615a06]

def area0 : Nat := 0x4b5442212537af4dfd0cbd7fcc84a60af1ff9ff0c7a7fffdf4900322902377fddff76bcdb5444b48a409dcbf77ffdffe634d40b26b06fd6f4dbef7f7dbc9401580d13c535564b5fdf6d029008a9a736ffc31e29ad3bd3511082008dcbd37fe5bf52b51061028c7600a411397fdd753e088086591d7577fc10b4ff4112d22902772fddffb7ff98d551aaea61bdb6f4c3edff6ff1d5252a9d7775dd6d61dfcffc4e426a0106539d156adff76f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x33f3997c7c28, 0x17eb711461, 0x18ab0cc428, 0x3524da210c04,
   0x3514e26ce028, 0x1a74447c03, 0x1aab50d03c, 0x186b50d431,
   0x3154d9c47c18, 0x3368c26c602c, 0x3448cb7186aa, 0x3368e37db601]

def area1 : Nat := 0x795e10614502da049e653d9360da136d0f68268040124e4d95d64d3b5ff5bed661cf7b2be5cf6d7ff77da97d8863bfbcdf5f28ca24b41b7c6218c9a5b486d034dc6f5cff95a53b6e6da73d85fc14d08c04793df6d5f484100800122b68083294484125c0420ad783be0250318b08d461308d735609909736dec2b2310a280820a48029028429a1048100108a60318bf3008c1871c0c23b0ed82c63fdc2630e4a680a6029f08218d66318a69

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3558dc609e18, 0x2e5571c46831, 0x315832a07c2f, 0x19b2a51006,
   0x1a51c07830, 0x2db609cc500a, 0x3548cc35448a, 0x31569aa47a2c,
   0x34e9b3d4a244, 0x1a73f4f45f, 0x3376519ca230, 0x2d46230c7e3c]

def area2 : Nat := 0x2081d7f0001a2a2410c2130848c237bd21961293ee6b79ec72388d609452949c017ce7908c04016d01048e3c36c1906769100357f5044100549345390ac00021a0010402000861e48602191d7f1452b6fd496c2371c404012d0196039a002125a6b74dc86135f7d1b25d5759f184427a99af6bf8e7a77dcffe37d43d0431d9f41140690487bcd4050064001005e019e861c5bd0580220863c0a202c23ff08800a4082229f8a680028b78001

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x30c619c4b23d, 0x2d44f9946e18, 0x30d63248500d, 0x3559b2a47a30,
   0x3468cbc1be73, 0x18ab10de28, 0x1a33711461, 0x1a7350d03b,
   0x18db24e251, 0x18e26cc003, 0x3465328d143b, 0x346a2bf5b876]

def area3 : Nat := 0x3bea63a8efa7ff86d6fff9eec8c627e8109043480025e096909a202089b4000001002009205f416c0671bffec873f7e42309202088b6829800020020000b6814c06513de4400310c24027829ea0ee2afe8a6abfa88ac82030884b02020c23324c0012d80bf8824aacb04928c20da096037bc495a126825a26a0014104208086028a41410c2082080010440840000884321c401410420840442e8439809240049642798a9b2fa9dff9b6f3f9

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x2ac450e05e2c, 0x3524d9cce227, 0x3368e399c416]

def area4 : Nat := 0x10c2473147053414d00000180430134e59e9458492926402000804d31248481000a498431802840100080218086430d4d20000008002008a02080000210028024309c00900b64308000000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨5,0,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨5,0,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1923

namespace Seven.GateStar.Bank

theorem r013504444 : AllLabels ⟨0,1,3⟩ ⟨5,0,4⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs504F.fits Hubs444F.fits Hubs013N.sound Hubs504F.sound Hubs444F.sound true 0 Joint.F1923.selected Joint.F1923.complete

end Seven.GateStar.Bank
