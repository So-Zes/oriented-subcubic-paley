module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs413FSound
public import Draft.Core.GateRowsData.Hubs544FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1895

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs413F.chart Hubs544F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66cfb7617c5e20, 0x68d055faecfa2f, 0x65d0d712411453, 0x67d187ea40b20f,
   0x69ce870b512449, 0x6892d7a1c4b218, 0x688fb65a88ae0b, 0x6530079a88fc1e,
   0x67cfd7a2e8981e, 0x6712679ab90210, 0xcda2490349641e0a, 0x61cec55204c430]

def area0 : Nat := 0x21820000108ff23faa1807108c12a92210068021c2778a00004011628719140008290047839c64100061a4031424501

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x64d0d6126d2444, 0x68f3e90ba1663e, 0x67d238caec9a0f, 0xb6d26923a9443e0f,
   0x5d8c3481d0d449, 0x6652d82bd16028, 0x5a293389246a1e, 0x5f6e04da44ae10,
   0xbf5e8b139964280a, 0xc99d8811f07c2002, 0x3367abb10208, 0x31582aecf430]

def area1 : Nat := 0x5ca850812c08400000008440449042051417ea0da800083080420000020c00092244030000000221b009920c0020000588

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x61aec49144903a, 0x64d196a1243c0b, 0x606d33d1c4b21e, 0x65cf4579cc7828,
   0x68cee5d9d83017, 0x66d1e468d86220, 0x663057a2c0ec57, 0x5d8d449a48c651,
   0x64cf071a88ae20, 0xcf24ab5599dca82f, 0xcfa0d05772e8a81b, 0xd3632f3579d89038]

def area2 : Nat := 0xc206001c28000a20e181002070800028030c00200590798b02184010248000cc24480020409002247420208800

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xc95668a301503e17, 0x34e6a2409208, 0x30d74248a210, 0x5267d288ec2008,
   0x5eae56a15c4008, 0x68d3582ba0f461, 0x652ec619a84006, 0x668ea53261201e,
   0x5eaf33c15c400f, 0x5eaa6491d4900f, 0x65d0561a249a0a, 0x6ab2e90acce057]

def area3 : Nat := 0xa68a00a8a49ac20000000000310e3d61104a08a2101001b60020800000200000000000920e008020000010024010000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x67cfd72950602e, 0x632d4491244e0c, 0x5d8aa491442c11, 0x6a8ec351245822,
   0x65b057a1e0ae0b, 0x65d255d230ea1f, 0x65d05772d51414, 0x688a649124180b,
   0x68b0076248220f, 0x604ec51124441e, 0x606f45d9e83c0f, 0x688ec51248920b]

def area4 : Nat := 0x40010804001040480100000000000001000000100040014000000000158500001800000000860340500000080001902

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x67125729e85824, 0x668f976248e250, 0x60af459a28f454, 0xcca5d21772ecee26,
   0xd560ae8619b43c0a, 0xb8d26922204c1001, 0xbd5a275248801a04]

def area5 : Nat := 0x2080000000024000000000020000000028000000002200a0000000000000002000029c0004081000200b00000840000200

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5)))

theorem complete : Covered exteriorArea :=
  ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1895

namespace Seven.GateStar.Bank

theorem r013413544 : AllLabels ⟨0,1,3⟩ ⟨4,1,3⟩ ⟨5,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs413F.fits Hubs544F.fits Hubs013N.sound Hubs413F.sound Hubs544F.sound true 1 Joint.F1895.selected Joint.F1895.complete

end Seven.GateStar.Bank
