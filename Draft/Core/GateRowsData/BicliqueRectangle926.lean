module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs042FSound
public import Draft.Core.GateRowsData.Hubs210FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F926

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs042F.chart Hubs210F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc75c872, 0x1ab3554035, 0xd58e439, 0xd5a3aab,
   0x19cc74c653, 0x1ab3906a05, 0x17230cd627, 0x1a2364e429,
   0x1439446a00, 0x16430d4e72, 0x180390b61a, 0x19b43e1ce4]

def area0 : Nat := 0x13e78286066af55bdfab5eadc9b06eddbb7ffeeef11bffaf22fd78f065dfcfd73c7ef0b7fffbdfff59bd7f4aaffeaffffffee683de77fffbfbc56fbfac3ff9e3f581ffff5efffbddab11fc6fff6ed4233bbc52bfebc05fdbeadc3dfbd06ffead7a3724c1bb7669ffffb3e56fffbff9f9f1c27fbffeddf3ff83ffbf6eaff966ed7f3fbffbbfffffdbbf1ff9ffffefdd8d9efef0f7c7ff760ffffb57ffef36e841f1bffd9bd5affefddeffef

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1ab2710a29, 0x1a3224c80a, 0x16a270b41a, 0x1873190c39,
   0x155a289e03, 0x16a200a600, 0x1a72acc83a, 0x32887ba17035,
   0xb90f861, 0x1a6bfdc8a7, 0x18ea70ce2d, 0x18ea8c8e2c]

def area1 : Nat := 0xa7efdebf7ef400000000000029f9d1248d9d28d181c68c1e3d72406891a3459b302c80a3252b34fbd1f303deca4dc8fc69e7ec46b67675fdf6557abf7a2060c5f51f9d2b507d9fcf8eaa7efdebd7ef4b351ee07bf7acc9b3544051b6a0d15088ceacf76c8db776fce834420aaa2a68df1b747dfbec4d1c00c402b14686845e440f1b646fbabfffc9b016ddd1f7eef9f083ee9f117cd9a054cdba367633ba28499b137dfd122e0d15aaeeefd

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1519746421, 0x17eb699014, 0x1ab475ac73, 0x18eb913a3a,
   0x18e9440401, 0x19b4755a53, 0xd5a3a39, 0x1ab4486e1a,
   0x16daf8e435, 0x1ab18c720b, 0x1ab3fd5648, 0x1722ac6a1e]

def area2 : Nat := 0x5a3ffed028f6fdfbbfeedffe7cbf3affd98fdeec8f30bfea1a7fdee101f7fcf0fae4a2b7bcfb31efc11101efd8dffb7fffde7c781d64fffbf6bdc2bfbb169ffff40e3fffd3effeafce832ed6bff6e7c281fffcaffff404bd5800eb90b04efd0377e172d0ebd7261e7bb13646dfaa6ffd5bb427ddf3406f1b8006abf4e7cd804403fba37e8dfbbf7941a03480fdc7dedd283ea11b777ed008f6dd01be6e91100cfbdbb3cf910a246fc1b7fe9

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x18c1c8c215, 0x16e21d0a00, 0x18ab6d8657, 0x18f469c862,
   0x18cb507227, 0x18a9c8280a]

def area3 : Nat := 0x80000601100400110000880000000000000818000840200080000000400040000a30000123468d18144010004400020048c0004200000028c003020002000040000009182468c00000891a346051000080000408996a354bdcaf6000000000000706807877e3d2a502850a15a910a000804a20e8d1aa4e8d3a508140000a802a3403400f5e1d3a3449d1af4e9d380000d0041ebd7a61e3dba14a813a008002a140b9cad2c9d1ab5efd7a

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,4,2⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,4,2⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F926

namespace Seven.GateStar.Bank

theorem r004042210 : AllLabels ⟨0,0,4⟩ ⟨0,4,2⟩ ⟨2,1,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs042F.fits Hubs210F.fits Hubs004N.sound Hubs042F.sound Hubs210F.sound true 2 Joint.F926.selected Joint.F926.complete

end Seven.GateStar.Bank
