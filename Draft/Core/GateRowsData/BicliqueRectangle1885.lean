module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs404FSound
public import Draft.Core.GateRowsData.Hubs553FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1885

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs404F.chart Hubs553F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x34a82b8d583b, 0x345762a0e002, 0x32e8c2bce621, 0x64cf0729d88c44,
   0x678e55d9d45824, 0x6531c3a180a020, 0x63cf8541fcfa08, 0x67d238d3983c0a,
   0x5ced1499e0ec3b, 0x6a0e53b0e04e14, 0x31870a489010, 0x64ae54f1d88c3b]

def area0 : Nat := 0x20811082001ed6000196679cd8001240651e7f5d64698a99a0000000000175d02087300b7c00000817d59acc520b2fb00f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x31e540ec601e, 0x3268f3fd5074, 0x5eae546204b03b, 0x318709f4c43a,
   0x32e8f3cd6673, 0x3187a2cce60b, 0x35081acc7a14, 0x2ec569d8760b,
   0x34a82398f43d, 0x696e5702b4ec5d, 0x350813809204, 0x34382aecfa16]

def area1 : Nat := 0x80000000004244086037a84353590082318ade010c369c24440100002514092000129b3490861041028465e00c62399c33

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x3186ba489201, 0x3538c4487410, 0x3268f2b4e81e, 0x5f6e154a20de08,
   0x6a0a63f9f41601, 0x5eae56ca482006, 0x6a0d7371404a01, 0x614e6460f4280f,
   0x66b1a732a03c0d, 0x1a8ab0ec3d, 0x32e92a94ae27, 0x33e7f3cd662c]

def area2 : Nat := 0x2288002a0eed2d000056b0000082a4943000268000a029ca700000000000c2308209600820000248029a08201f60a78315

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x350829e87a1e, 0x33672a481002, 0x35083b94f46d, 0x31e709d47004,
   0x3558c3895873, 0x35388ba15a02, 0x32d82b99500a, 0x3438c1d8761e,
   0x353a5b855a10, 0x3504e1ccb217, 0x630e5380ec4216, 0x69cd45f1d4cc3b]

def area3 : Nat := 0xa0880000000086000208c025004020000009034084a2cc000a088000c4162122008114000180280002108434100e49f057

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x63cda5f2bcec3b, 0x6a70e81b95123b, 0x6a1005d9cc421e, 0x5cc731e89c2c0d]

def area4 : Nat := 0x2109e858000000000080240000000083

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1885

namespace Seven.GateStar.Bank

theorem r013404553 : AllLabels ⟨0,1,3⟩ ⟨4,0,4⟩ ⟨5,5,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs404F.fits Hubs553F.fits Hubs013N.sound Hubs404F.sound Hubs553F.sound true 0 Joint.F1885.selected Joint.F1885.complete

end Seven.GateStar.Bank
