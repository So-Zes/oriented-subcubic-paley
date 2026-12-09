module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs114FSound
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs345FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3022

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs345F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31c8cb915272, 0x35671264e239, 0x3568db900c03, 0x353a93897231,
   0x1aab8ce401, 0x354a83913271, 0x2e43a8f87a2a, 0x2ae3a9247c1f,
   0x32b8eb88e43c, 0x2e6719c87c15, 0x355721d4be06, 0x3418e348d261]

def area0 : Nat := 0x1f37801abd1cff7efdddd6fc0000000000003bad3df7febf0090000fefc2c6a34f7ffaedc03b5f3ceaf6f3d033f7ffc9f0cd59abff5db8efffffdffefe27cdfbffff7f3fff3ffffbb71ef9ffffffcfc5f3bf5dffeffa4001fc06efe03dfa77f007b019807ebc8805bffebfdcfdfc000000000000fff807ef0d77de8c01bb407fffffebfdeddfffff35fde7efebbdfafd6237fff7fd7f797bfbffe6bffebffffff75fff7ebfffffaf773f7f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2e3659d47223, 0x324692a5144d, 0x3526e2e4d24d, 0x2ea5f9e4be0e,
   0x33e9b4511461, 0x354a73e9c4ab, 0x2e46a2fcaa06, 0x3528ca71244d,
   0x3547a3915262, 0x31b7638c7c13, 0x3368daac7c2c, 0x35550a18981c]

def area1 : Nat := 0xfe02880f28e80000000000000a551a00047b997df3a3cd1db00000000000061fef7ba0df7fad1fef79a7fe43ea981471f8cbff9b5e79cbf514ffef346665c30af78eb21d0a7f67cd1daff46880b21ede529cc0734f7c0000000000000198073180000000000000000018500000002d7ffb2617fa3fb97f793b7c8adf779c02ff40026844c4e7c3f08ecf067fb9f3fff1b0de00b5efc1885ff4468dbde4602029d89b4007fd50090073097ea

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3396e2ed3661, 0x34e8a3113640, 0x354a9470e439, 0x3558eb8d3616,
   0x34e93455a4c3, 0x30d5f8c45010, 0x356aaa6cea1c, 0x354751c49a39,
   0x344923e13271, 0x3428db6d2207, 0x31a791d4e403, 0x32b8eb88e84c]

def area2 : Nat := 0x3a803a010df7ed001f18074263e00d8046697740014000f686f807e155dbf3fc00a0002f876a0080503e103f017c609f4f7f80a2370f8dac00000002220fe00e85535df7f007c601f2fc00001fc02f3e00077000007f979c8d74203feebdde76383fc00000000000000000bf0afd7d79c8fbda03fcbc5ceb9227ff77f293b5a2ffa0f73fcd173fd6264ffe23ffebc4039c41fff1e5477d687bf1a277fe8d7ff

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x2e4659d47c2a, 0x3569b46db607, 0x30b792247e03, 0x32458a64ee71,
   0x354893495249, 0x3388e3b15469, 0x34d619884018]

def area3 : Nat := 0x3d444003e71d003e7b00000006e0528000480000c44068160007ea200065913a25b01d0808f5f0880d020000b4000000003f044a004131001d1200c24009df0000019704f89dc00084019c3c200000014001200880727218000400007901ec00000000000000000000000001ac46d51bc000d69007157c402000e3c80d0034805aa340000a067220a80000003ff9000002b019742fe0000004de407300000726200000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨3,4,5⟩ true 1 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨3,4,5⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F3022

namespace Seven.GateStar.Bank

theorem r133345114 : AllLabels ⟨1,3,3⟩ ⟨3,4,5⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs345F.fits Hubs114F.fits Hubs133N.sound Hubs345F.sound Hubs114F.sound true 1 Joint.F3022.selected Joint.F3022.complete

end Seven.GateStar.Bank
