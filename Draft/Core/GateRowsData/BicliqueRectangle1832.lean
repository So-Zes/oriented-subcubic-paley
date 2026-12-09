module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs315FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1832

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs315F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a91c47c21, 0x2e3551c07638, 0x3548e1d87029, 0x3528f3895253,
   0x33e92aecec75, 0x1aab81543b, 0x18dab87805, 0x3528e2b4dc3c,
   0x2aa388f80c02, 0x1a938cea3e, 0x3538e3555271, 0x1a838d6e3c]

def area0 : Nat := 0x6ad4c5c69f38ba3668dfe3cee85d1a0c49f3f2c70a8f3e34b76cd6aa56f93d3776bdd3e76f16951376cbd068f9f00acd1fb67c7c7007cfebde267efddac02375fc9b72e0153af36ecdbe1b5400e8016be7c6af7efde9abf3371afde2ead9a37e8d29a77e6831e7cfcb1c2a3868d25db35ea95bf4f4f95bf74f9d3c5ad6ccdb3f41a34040003402d921f1c01f2fad3af9dbe7e301cdd7fe6dcbdbf6ebc98b36786d5a03e8d5af9f1abdfbf7a

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1aac6d5c7f, 0x3557015c0c03, 0x1a8465c403, 0x34082bd0ee54,
   0x33e92aec7c3b, 0x2e3380f8781b, 0x3528da6d223c, 0x32a70248a648,
   0x355a94715c1e, 0x30d701d4780a, 0x353552a4781e, 0x3558e46d520b]

def area1 : Nat := 0x6f3b0c668dfb9b344451917ece9b1f0af8fa907f8f9f73f4fcfd518266bd7dbbf04947a3ea4e9820050bd48dd80006c00097fc04ebe38000000000201a8b8000010304d6edd11540cfabbff7c61cff637bd4c99d0ffdacc8179a17ee00d60dc6557b080c690be36a41cea67c5cf3d1b1c689daf5f2ef81a15f8fa1201183d6cf523760001b00025d70002f8e0000063468d9ea06000000001348348c07367e8000127c01a98def68fe553ff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x34b9ab897646, 0x339550f80a03, 0x315572a4e23e, 0x31b70240b60d,
   0x35571230f446, 0x32573af93c71, 0x3367530cea38, 0x35474a4cfe7c,
   0x34ca3a50ea20, 0x3528dab9520f, 0x171aa47814, 0x19f495c4bb]

def area2 : Nat := 0x520103dfcfb6e037e9832046c1bd1a47ebc9a0134145b80ef024c985d62afc8e9ec56a3bca482c4270a3d00cd8f13ec55f01fee88e834780018c00046a80d4c203d3c81220003268100960023912032003fcc0766cfc7086187f7e5a24dfa80c9d9b9cf6fc8f8fc68e5c6526e3cbc23b0085dad3e03a73838bab2002bd40f1ef48937aa4a3007e77f2023a1e1e00420416002a01f70a1f4f000081c801ae602700fd0007f4838ffbc9dbf7f

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x2e8572147013, 0x322772ccee59, 0x34c7a9107e08, 0x34e711c07c21,
   0x354a92e8ea3e, 0x2f84a248ae20, 0x355701e09006, 0x1a939ce23e,
   0x1a93e4e23e, 0x33e92b95c6bb, 0x325599e8b057, 0x33c98c707030]

def area3 : Nat := 0x533b1e4a00e3134dac1e0060499362c68159084568d1014ad6b13ba7e9778013cadfb022616880bc4a0d2e403f7661780001684700006cbd19f30401a25ede7fdaa17a00800106800200409021e0118034dab0e0003a4ce979a4059d9d37b5fd080182649b1ab5bfc9e1a34f5db102a4ee99a744095f3b7efcd10b228e1f7e740000f9d985e00000000000000035e6cf9c02001a597f00a4cd747441f7a20068aa203ffd41f0d36adfb76e

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x355a946dcc48, 0x351751d47021, 0x35582b696624]

def area4 : Nat := 0x60024804006c0007240028781e004800042806000000000187004000022452005201230000000000020350000000000000000000000000000000000000de039009200000010000081a02001000010fd18052400003e

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,1,5⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,1,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1832

namespace Seven.GateStar.Bank

theorem r013315111 : AllLabels ⟨0,1,3⟩ ⟨3,1,5⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs315F.fits Hubs111F.fits Hubs013N.sound Hubs315F.sound Hubs111F.sound true 2 Joint.F1832.selected Joint.F1832.complete

end Seven.GateStar.Bank
