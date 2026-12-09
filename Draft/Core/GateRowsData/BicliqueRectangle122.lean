module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs042FSound
public import Draft.Core.GateRowsData.Hubs243FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F122

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs042F.chart Hubs243F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab328de59, 0x1763914620, 0x18ea8cf472, 0x1519847208,
   0x1ab3f5d864, 0x19b2481606, 0x18eb5cf436, 0x1ab3eca610,
   0x17ebb0e220, 0x1721e8de61, 0x17a2acca50, 0x17ea486420]

def area0 : Nat := 0x126cc2a37463f46ad4ab5ea8d9f3b6dffbbfeed2d14be7af5efdfa94ebdfdf174e9e7a77e78bdf2f5fb1afd1e9f6bfffffffce8b7765fff37bc5affebc09f9fec05bffbcdef97efdab1feffcbf7fd62db7fe1fffefc049b30a8dd18f1d2b52adfab327cedb7feefdbb4bc52f9abd7bf7ea53af7f7cddba79e9df9e2f7cbd7ec6bf77a7daffbfffff3e0ddd97ffcdef16bffaf027effb016ffef37be5fbf6246fbff2fdff5836dff87fffbf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x17e2852400, 0x182a792436, 0x19f2cd1006, 0x18ebd5c828,
   0x17628cc808, 0x193455b81c, 0x1a13f5b410, 0x192bb08817,
   0x15d1006c08, 0x1a34917661, 0x1961046a30, 0x1a32487810]

def area1 : Nat := 0x5dbb9c6bde87ba749ff377ebf41a036adc857bad2b9dfa72e0cb8446019a706953f76700a8068d08950855e9d038c8ffefdfeb5deff2953effae3287ca976ef7f84805cb9d7efcdd02a41fe0feffe95a8508e37adcbc72783affdc922c0a314ad5a29604d4bb9604ef0abc6fc97bc10700140030e3828f008c1031ea47af4c0514b022a5aed7bf5853aa3fda461c6ad0a000a21c9e5cb47324cf003f7ef02a80eb939ffdc12b803ad1fe5ef

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x18abb05003, 0x14d9243006, 0x19f44cb218, 0x1882ed2437,
   0x17ab2cc441, 0x187bf56e92, 0xcf91410, 0x1ab208ca18,
   0x1662b90461, 0x17abb07c30, 0x19b444b224, 0x1ab441666f]

def area2 : Nat := 0xcad8a7ffd04e3f00d6a2b42cd0ba3576d00317afda877ae0cfe755c15ec57d6b150a7b3002cc0b216c8000fce2a88af8b3ef6ed53fe615ffbf6e0d962373df3f77980b9fe075b9ed090e2eccdfbf24e3794e7f7bbafe8d320008d12400000548c0020008010240098000000000002cd74e6d7ff3e440103248012a7cca3b47440130400802244c9972c40800276e9bf009ff82a35c31b574499146415b300029f308ed5d1064413700bd793

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x182aa5468a, 0x1a33209210, 0x1a6a789220]

def area3 : Nat := 0x8182100c0000200088062430400000000000000000000000000000000000060c18806001000000000000010000000010c0018000000020400000000010206084030000080062c3890c10000041000002000880600102060a6430f3908002201890c1a000000312000000000000000060010000001c707321e64d0ebc004000c20c0c002000c3038e00100c48835780080008408182154c14683501df2ebd3048900144030808003321871c8

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,2⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,2⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F122

namespace Seven.GateStar.Bank

theorem r001042243 : AllLabels ⟨0,0,1⟩ ⟨0,4,2⟩ ⟨2,4,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs042F.fits Hubs243F.fits Hubs001N.sound Hubs042F.sound Hubs243F.sound true 2 Joint.F122.selected Joint.F122.complete

end Seven.GateStar.Bank
