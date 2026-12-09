module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs344FSound
public import Draft.Core.GateRowsData.Hubs513FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1047

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs344F.chart Hubs513F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1842788000, 0x175ae47217, 0x19aac90000, 0x1a0a248804,
   0x1923690201, 0x167a849e00, 0x1689e48824, 0x199a40a016,
   0x1861c88e2e, 0x1723051c24, 0x168a04aa2e, 0x1a11b48000]

def area0 : Nat := 0x729c4b157d72dbc23e6bbf9ff5f59efffffdb6fedffaff4bffdffe5f882b31e08458440a6fe5fcc7b35ffdffffffbfca5a

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x17e34d0000, 0x168ae4ba02, 0x199c4d3400, 0x16fb089e04,
   0x17c3c87217, 0x1841e0a006, 0x1591bcc01c, 0x1881a0682e,
   0x1a12a53c48, 0x16fa85204f, 0x16629c6817, 0x1753089e17]

def area1 : Nat := 0x212334d425000077f8dd000018c655c0168f77fa4c4673b6d1a56a520003d7fb5ec5a27d7ea52f5ff7bf3edeee3795e12c

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a61b4982e, 0x1591bc1e01, 0x199c20a001, 0x167a849003,
   0x199b5d1007, 0x1841404e0e, 0x1843d4a00e, 0x1792048817,
   0x17ab5c702c, 0x18a1c8aa2e, 0x342379400c00, 0x1a0a248808]

def area2 : Nat := 0x210d1bd10650e82083ddf03e412c1574908b1ce8122001ef7effe0492fbf40122182cdcde6eefbf3fef7fbdfee6d105

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1841401c0b, 0x1899bca016, 0x1a63246817, 0x1611a07217,
   0x19cbc87217, 0x164a04aa17, 0x17c3c8aa17, 0x16d308721e,
   0x1791a08824, 0x1882e4ba24, 0x1959e4c024, 0x164b08d024]

def area3 : Nat := 0xa60a84bb2ace90a377c4b8020098b2eec4ce336c2eb4abf6f0c70000000221202000008a6c000884a29208602908c24000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x172280f224, 0x1883210224, 0x16ba78de2c, 0x1a6190882e,
   0x19ac4d3c37, 0x18e37d045d, 0x16fa850260, 0x2fc6b9bc0a00,
   0x2df379105800, 0x2d3612202e01, 0x2f5699bc9002, 0x34267a848016]

def area4 : Nat := 0x18e4000000010002108cc16d05d00a80420021000016d0028100740c73440000000929063dc5304278ce102dc07735c481

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F1047

namespace Seven.GateStar.Bank

theorem r004344513 : AllLabels ⟨0,0,4⟩ ⟨3,4,4⟩ ⟨5,1,3⟩ :=
  Masks.labels Hubs004N.fits Hubs344F.fits Hubs513F.fits Hubs004N.sound Hubs344F.sound Hubs513F.sound Joint.F1047.complete.read

end Seven.GateStar.Bank
