module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs134FSound
public import Draft.Core.GateRowsData.Hubs345FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1744

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs134F.chart Hubs345F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1711d8e23e, 0x172aa87018, 0x1aa4615246, 0x1aab88300a,
   0x17195c7c13, 0x1571c45021, 0x1711d4781a, 0x18d8f05a14,
   0x1a92887018, 0x1aa3841003, 0x18daa8e021, 0x1711d8b038]

def area0 : Nat := 0x37d27bbfdffeeffef6ff72daa79df7bcb5a16d2bfeedfded737d0739fdbfeeffef6ff62daa79df7b8b5a16d0b7ca5bded7

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1aa8e02210, 0x1aa9cc7024, 0x18e2300c04, 0x172aa8a63c,
   0x1751d47c1a, 0x1aa2a4b254, 0x171a447c13, 0x18d9f07014,
   0x1551c07c14, 0x18e0e80c01, 0x1669c41403, 0x1719d4980a]

def area1 : Nat := 0x3ff795c62d8920a4a57ddbff782c405392ddde5cf410005b43ff2d5f20c0d21a4ae212adf4820485392fa08621200025b7

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1aa1c4700d, 0x1aa1f07014, 0x18db807c17, 0x18e2a8e018,
   0x15f8f0260a, 0x1aa46c700a, 0x1aaadc7013, 0x18db98e013,
   0x1aa2c4ea16, 0x18d9c04419, 0x18a2a8863c, 0x1701d4983e]

def area2 : Nat := 0xc6f61084d7440100014034d2534d5004108612a00144361b844354944f7441139814037da03cc5004c20612b9ad1470000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1a94702603, 0x1a92a41a05, 0x1549d07005, 0x1750f01406,
   0x18cbc01406, 0x17110c2806, 0x1aa9cc700a, 0x1a6b8cea0a,
   0x1aaa88780d, 0x15c1d47c0f, 0x1aa0e02c13, 0x18db987017]

def area3 : Nat := 0x8280001611c50bbacc94021a4235942ca200006040610000082819054b40842ca8108afd512900008e424a04210fc0000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x1832a87817, 0x18d38c7018, 0x1a246ce018, 0x1731d4782f,
   0x1832a8983c]

def area4 : Nat := 0x451000004000000410000000010000000004410000826212cc5b00028c20000849292a000010018020204410018

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F1744

namespace Seven.GateStar.Bank

theorem r013134345 : AllLabels ⟨0,1,3⟩ ⟨1,3,4⟩ ⟨3,4,5⟩ :=
  Masks.labels Hubs013N.fits Hubs134F.fits Hubs345F.fits Hubs013N.sound Hubs134F.sound Hubs345F.sound Joint.F1744.complete.read

end Seven.GateStar.Bank
