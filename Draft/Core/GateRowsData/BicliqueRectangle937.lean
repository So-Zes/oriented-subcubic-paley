module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs044FSound
public import Draft.Core.GateRowsData.Hubs453FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F937

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs044F.chart Hubs453F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x10f2721e4e, 0x10b374b872, 0x10221dba39, 0x1318caace4,
   0x11ab215672, 0x1191923a39, 0x10202a9e32, 0x1010421e32,
   0x100a8e1e32, 0x10b2527415, 0xc58b815, 0x14e21cb815]

def area0 : Nat := 0xf79f73fb08fe7b192500192e4649b08c6ff42174a5b28ff7f12c0008e378000fbff8de0309aee73dc6d1ab68084430b42f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xb750e5c, 0x117cbe1ec8, 0x10dac29e64, 0x11341d8032,
   0x102d198064, 0x10188590c0, 0x101a8e1e32, 0x13188cb8ab,
   0x106be53a23, 0xd5a3aab, 0x11aa762c2a, 0x106a527415]

def area1 : Nat := 0xe156fffadaa10d3de1b6c0202bfe6ffa9fe3ff8f6eedea96f01092646ff8248affabfa0201bee6ffb2d8afe908c438f6ff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1139395672, 0x10b8caace4, 0xaad9039, 0x10b28e1e32,
   0x10b2e21e32, 0x113cfd8064, 0x10d3b93a87, 0x102c4a749d,
   0x10d1de2c5c, 0x101458b872, 0xc75c872, 0xb915639]

def area2 : Nat := 0x8a6d41526d05b4fffedf79ef9dfd36d27beaf795b48a6b411abe9aa88574ffcbafc5b4bef88643ff2fbe8a68ffcaf78b69

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xd58e439, 0x13c8caace4, 0x11c45a7415, 0xaace400,
   0xc747200, 0xd59c800, 0x1011162c15, 0x14e20cb815,
   0x1042f1ac32]

def area3 : Nat := 0x43998c763184a4412400063198c6008109102298c663190e7fdfffdff39fe7379df51d7b5fef7b0cd651dd7f9cff39ff7f

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F937

namespace Seven.GateStar.Bank

theorem r004044453 : AllLabels ⟨0,0,4⟩ ⟨0,4,4⟩ ⟨4,5,3⟩ :=
  Masks.labels Hubs004N.fits Hubs044F.fits Hubs453F.fits Hubs004N.sound Hubs044F.sound Hubs453F.sound Joint.F937.complete.read

end Seven.GateStar.Bank
