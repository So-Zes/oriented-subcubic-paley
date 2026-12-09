module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs123FSound
public import Draft.Core.GateRowsData.Hubs144FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F250

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs123F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨2,686,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x355a3465e4a3, 0x346521845003, 0x3198b38d4630, 0x1a3228c218,
   0x3549b38d1c28, 0x1ab28d1451, 0x2e2691c47c2f, 0x3468d9c4c832,
   0x16e28cc228, 0x3527eb54600d, 0x31c55288ea4d, 0x1ab3711420]

def area0 : Nat := 0xb62cfeb06adfcb9f2a54a16be4cb1e2c3c7532e380ff2e0bb972d5ab97ad40106045c3af8858a374cdd3f7ae589160e5a800ac01b164d9cb010e14b862e38b5fb83ab5e2850b3204d9b162c58f161c5cb97265cb1707d8b3f2c58b3f6afcb9528d0f022c7831e344abfee2beb04ec583042a58350059893602fc21624d9b264dd8b16000001400083124c59b262c402152c18b8e207ce0e0879b762dc89366c1ab161858f572e5c9972c583

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x2b2519387030, 0x17eb50f461, 0x2a446970a205, 0x3528cc01a43e,
   0x2f671a1cc232, 0x1a3475b86a, 0x2e4538c44606, 0x192b50a228,
   0x3227ea8cc228, 0x1ab4554628, 0x2e36b290c461, 0x34e9638d90a3]

def area1 : Nat := 0x16ac58b566c58a362c4003028408572144811ac453f62dc28162cc8b940005b362d4c875ac52a93a806ad4004aa9422408d6ab56ad2ab582060158350a0c9112240100000c49d467d6b002040a002810010044003026d7bbf0b71a173e7df8f166cd94177ce5a045c653cffb762cc00a56367ab16005d35e1598380b14ee032758900ac6af422e10885294020401c9176644bb00369858bec488142cc80b22e34a852a542852c4d78c14805

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2d4298e46003, 0x3466e1845001, 0x32c54a286003, 0x31c80b706007,
   0x1a34753618, 0x316632b8e262, 0x352a6b1d846a, 0x19b3906218,
   0x17ea4ce430, 0x1971c8a228, 0x3197230d7864, 0x30b793710e30]

def area2 : Nat := 0x46482126280345bf1e3c5af5fb67ef9f162cf52f00bf78306446907a750b1d004cd903a70ba87ce5db02ee88f95c48207fe1888460c920343ce0f1c0f7d10240019824554397af1e3876a5ca974400a80040a142000a6921cda600bc6cf8f34609162010f84007843f2c383065c3a412004ad82d448502062dd88782c5967c0bf122e5c102347dc2e381832c1050b003c5275e90084e9972b42c4ca832e0cb8e173e7c3000018d1e2c5801c

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x2bf339441a04, 0x2e351a147830, 0x18a9887230]

def area3 : Nat := 0x428000012000001a2000010004081200008180040800100090080000000002c58b56ad5ab00000200028482060c000040c102448012044840000024000102800a04004000000000000000000000000000000000000016000001228481040000000004000000008000010002000810400000100000300000001600000040400b000000000000001428000002c080140808016000000000000000000000000000000000000000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,2,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,2,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F250

namespace Seven.GateStar.Bank

theorem r001123144 : AllLabels ⟨0,0,1⟩ ⟨1,2,3⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs123F.fits Hubs144F.fits Hubs001N.sound Hubs123F.sound Hubs144F.sound true 1 Joint.F250.selected Joint.F250.complete

end Seven.GateStar.Bank
