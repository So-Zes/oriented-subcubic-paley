module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs112FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1689

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs044F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3538e3955470, 0x3538cb8d5a71, 0x5caa9380ec5213, 0x630d5621bcc001,
   0x6a4e03b0ec3e1a, 0x66d1873240d23d, 0x66b1a701d8780d, 0x3508db8ce004,
   0x3528f2a4e802, 0x3548cb94e03a, 0x626e5561c47013, 0x6a11c712207a1f]

def area0 : Nat := 0x20001000003e3d0003fedafca108f3d6a52ace518cb68b82f308010000035770122b4cffda108e595e50b8a555cf6ba407

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68b1e541d4ae2c, 0x686fe528b4521a, 0x638e13b0e05e21, 0x63ce0561cce02c,
   0xcaa2edb2c14c7e2b, 0x319702a8e83b, 0x66f005f1f86e25, 0x6a8e163a811002,
   0x318702b87c01, 0x6a918783547405, 0x66b1a729b45a28, 0x626d3560ec5218]

def area1 : Nat := 0xf02c0008421186080093258316536489254d07f01cee3d5d503a800000000f8000193301a002223f80b847ed0600328000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6a51c7c3855a3c, 0x6a119751d06805, 0x640e6702a0e63c, 0x6a0e65c1c47a38,
   0x618e5609c4760b, 0x6a8da5e1cc7a1f, 0x630da399748c0d, 0xd1214bc2f0b4260d,
   0xc5de0a23716c5619, 0x638e53b0e05a0d, 0x6a518569d84e16, 0x6a718570f02606]

def area2 : Nat := 0xda8261826040d0d246691d942d28b64308034e212000125001a8e2200004018f2c0401904a5025803088cadbbe

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6a10271ab4fa27, 0x6a31356118760d, 0x63ce2549ccbe13, 0x5cca846224ba13]

def area3 : Nat := 0xc380000000000000000004300000000000000000000000000c380800040040000000004310000040450

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨0,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨0,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1689

namespace Seven.GateStar.Bank

theorem r013044112 : AllLabels ⟨0,1,3⟩ ⟨0,4,4⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs044F.fits Hubs112F.fits Hubs013N.sound Hubs044F.sound Hubs112F.sound true 1 Joint.F1689.selected Joint.F1689.complete

end Seven.GateStar.Bank
