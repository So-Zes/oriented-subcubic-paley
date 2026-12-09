module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs414FSound
public import Draft.Core.GateRowsData.Hubs543FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2568

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs543F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2f44b208aa34, 0x34e592382c08, 0x3086191c4e20, 0x3368abe0aa20,
   0x3057a2ccf065, 0x33e79104500e, 0x32e8a2286010, 0x32b7a2cc8224,
   0x3465da28f00e, 0x325411541c0c, 0x3267a2dd3210, 0x30b491602e10]

def area0 : Nat := 0x7681bd02691bf00011de06f47ff06b00001eec5bf13c83fb1fecbff067c79e3afc1be1b7c5ff27f84b313fcdbf06404b714c45f712c412916fc1e606d41580e6919f5ffc3984ffc0870160108443d01944bd17544147ff1dfc0001dac4e707bc52b1f961b9b7fc779a77cdf707545d394b6535073252f179c18c977c59916f4dce96bcdff14ecd6b06745103588d57348c56186c8db3967c5141454d73252c749196c1051d7410414bc52b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2cc5d9e8ba3f, 0x2f46a2c90e40, 0x33d92a84b220, 0x2ec59100200d,
   0x30d823acf430, 0x305662c53282, 0x3234b2190807, 0x33340164481f,
   0x32c6624d0459, 0x33382b3d947a, 0x33e5ba44d210, 0x2fa663092c41]

def area1 : Nat := 0x53de5fee7fa5ee36964fbd76c6d39af8570934c5a4936e44900004b40252422021000010839f7b79e978a77a4a6992ed2a03180000248082129a08a0003dff9082008f53fc5df5da9daf3ff5fd96f25bc77da09a2228cc371fdcdf631d84c33dd8ff99fe67320d6caf3bfc0003bfc16c14bc59f2088d6d0028c69000000000000000000000000159f71cd5df433d09f0630165110440330c4ebb229c697010500cfbfd2dc631eeff3bdfeff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x32e783296659, 0x3256d32d0459, 0x2f8512384e10, 0x3335ba00a241,
   0x32551984b007, 0x2f461ac48e28, 0x32e82ac8b220, 0x33e7ab30f220,
   0x33195c1598b3, 0x3235d9349808, 0x2f850a08b21b, 0x30867a383e10]

def area2 : Nat := 0xfc83be56f4bbc26b832a391c657124039b93dc6541ef8200920adba936e42396fe42e000000000a149501200964308490dffc3fecb3f6ffdbfc6559fff4fbb69c4f12798db7f3dc8c7912e4fe1b7766b1afc6571944ce40b4a10da534ff73bfebbf00000000000000000000000008d50b40893b774ef78fec009018b29bca7f2fd020b23f4bf48402be800020000000900aea89eb0070003067c9ff21f00000e20a6c08200000a20bfc2ff

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x336793092655, 0x67cf467224fc0e, 0x3087a2cc8036, 0x3117abc93679,
   0x33382accf408, 0x32b7a2390047, 0x34a9348d8e0e, 0x33d98bb0f410,
   0x32e82ac53282, 0x34d4ca008028, 0x33692aecf01c]

def area3 : Nat := 0x401953d000110d0001042443296eaca455c44a794f927fb05d7fd4f4d77d55d00034f786fe0be000209282680030949211001157614c100054d1040410a009d2930cfd37f45dd3dfc7554ab57f14d153f453d040441500149c52510861256084100101004a134e4008200009812ac0000480195034019c004009b053452916d4901000085637e4d6b100453125a841035ec56906417f94ffd2d947c9006536506514f5e340001e51795df69

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨5,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨5,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2568

namespace Seven.GateStar.Bank

theorem r034543414 : AllLabels ⟨0,3,4⟩ ⟨5,4,3⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs543F.fits Hubs414F.fits Hubs034N.sound Hubs543F.sound Hubs414F.sound true 1 Joint.F2568.selected Joint.F2568.complete

end Seven.GateStar.Bank
