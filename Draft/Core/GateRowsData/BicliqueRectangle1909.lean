module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs415FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1909

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs443F.chart Hubs415F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66504781183e16, 0x5f0f0761f08c14, 0x67aea3b9c4b013, 0x656e7491e0b40a,
   0x6973283add6a8c, 0x6a9194ca30760c, 0x5e2d94a9308621, 0x65f205a9748c1f,
   0x640e23b964781f, 0x68d32833b9782c, 0x6ab1274aa0ec4a, 0xcae32f174b84fc43]

def area0 : Nat := 0x441923300c53d040000016a1102149453d14409af32885070a381001a08003520c4411201501130908206385961e28103

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x662b848a208c1f, 0x5e2a94a9c07801, 0xc821ae75dab0ec0a, 0xd4228cd3a9604410,
   0xc8e32732a0f83c13, 0x68121752b02813, 0x67b1983ba89813, 0x6571973aa8ec11,
   0x6ab268cba89414, 0x67b235a950420a, 0x5e0944610c6c0c, 0x665067a2c4a813]

def area1 : Nat := 0x602dc0a0000080252a1050000c8a0000080c024018e10a481100400c0044500148098a00001822de45303cac10c0444709

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xc61c6a03c10c400c, 0x65f23832f96a46, 0x5ecf03a1181803, 0x5c295461602206,
   0x6a8f872aa88c22, 0x6ab06732c15c3c, 0x664f05ba309014, 0x6a5157b1d88c1a,
   0x5ecf13b1609021, 0xca23cf5709f0500a, 0xce5e0a83f8f82208, 0xd55eccb4e204ec0d]

def area2 : Nat := 0x1250080042320e48440020001001c23800212594944e3d085000000340200004260000422100b000109002280024238000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xd523d127b3a8fc06, 0x65f045aac5203d, 0x67ef4711c4a813, 0x6a8e95724d220a,
   0x5dcb83d1c4780d, 0x67f0658a44a830, 0x6a0ea51264860c, 0x665235a9e08c0a,
   0x66506782dd1814, 0x63d0755244a81f, 0x67ef05a9f0ae14, 0x6a9183c140740c]

def area3 : Nat := 0x2085203008e38000080010804080080000130800804808d406801b200000000208081068806f03150410258121

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x632f0541d0de11, 0x6a0e16baa8b022, 0x6811283b9d6276, 0x6571c711e0ec38,
   0x6450a711d4980b, 0x67f20399503c0d, 0xd49dcb839968420a, 0xbe5e6a93f1687638,
   0xcba18b5489cca83d]

def area4 : Nat := 0x240084880c04008802900020086800820100004000000008000010404040000004000000050000004a0

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1909

namespace Seven.GateStar.Bank

theorem r013443415 : AllLabels ⟨0,1,3⟩ ⟨4,4,3⟩ ⟨4,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs443F.fits Hubs415F.fits Hubs013N.sound Hubs443F.sound Hubs415F.sound true 1 Joint.F1909.selected Joint.F1909.complete

end Seven.GateStar.Bank
