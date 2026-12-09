module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs241FSound
public import Draft.Core.GateRowsData.Hubs440FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F540

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs440F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x696f172acc8a0c, 0x66c9b49124420a, 0x68eee4a1e8e811, 0xd025d228320cb417,
   0x67f208d394b211, 0x69107762551846, 0x69706722d51401, 0x6a33f7a2e0ec0c,
   0xcfdd8be4aa1cca50, 0x5f2ec3b95c9c14, 0x5b29b41914400a, 0x590b337168642d]

def area0 : Nat := 0x86bd1cb0208120000000804a10e304801a046ac1ae06a91a9108c49702080a3076cd2904240b432ac5b7172c587062c493

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6450d642d4b410, 0x65f15739cc440e, 0x685076726c8c21, 0xc1ddc95270f44200,
   0x68ec6539846a0a, 0x664c35e1f06420, 0x6430578a0c8a08, 0x5faf5672a0ec21,
   0x60ee06618ca821, 0x640b8561e87622, 0x651186b20c480a, 0x6970f78b29668d]

def area1 : Nat := 0x80210000002423d26e4be000340bd2ff49bc26a4a4903b40b068c20809a4494048004200083f70c004100e0820a048c393

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x659166ca90c614, 0x65f0873a91044e, 0xc8a0ace5e2d4f82e, 0xd19e295228c81001,
   0xca9fa83321682002, 0xca96073359501400, 0xcfdb8c3438902201, 0xd1e0e77319503014,
   0x6652586b989402, 0x690ff632489c46, 0x66d1576248280a, 0x65eee411c06a14]

def area2 : Nat := 0x144194046e4000318d1b6814002906f4d0a63cc960e4690231508900261a580008400005888869696023108c9802684

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6973a872f8f45a, 0x655066a20cb42d, 0x654bc59a48920c, 0x5dcec49a088a0c,
   0x67f2e6e254a60c, 0x67501460d43010, 0x6550674ad51450, 0x5f2ce3b1184202,
   0xcbdece66b1dc2800, 0xbe5d8a8239045414, 0xcba0cec5aaacc24a, 0xd19faf4551ccb23d]

def area3 : Nat := 0x94e000020a00280403001000400000a211096e300d34c802100022082484514822800016de124049259e862871c061820d

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨4,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨4,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F540

namespace Seven.GateStar.Bank

theorem r001440241 : AllLabels ⟨0,0,1⟩ ⟨4,4,0⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs440F.fits Hubs241F.fits Hubs001N.sound Hubs440F.sound Hubs241F.sound true 1 Joint.F540.selected Joint.F540.complete

end Seven.GateStar.Bank
