module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs234FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1056

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs443F.chart Hubs234F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1054569c08, 0x131c76ac41, 0x10f4c40092, 0xc75a892,
   0x1200016649, 0x1003525c49, 0x107ac40049, 0xaccd449,
   0x1021ca8c08, 0x1191057608, 0x131aac8208, 0x119559fa41]

def area0 : Nat := 0x709ac3bfbff4f3709a6bb70bcc23dbed806fefef2ff8ff4f3fffd675ce7c000e5fced7fffdfdfce7f3fffffdffffffdfd7

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x11cd19fa41, 0x10520a9c08, 0x11c9057608, 0xc14d4b3,
   0xd58d449, 0x1014569c08, 0x10226e1a10, 0x10326e1a10,
   0x11a3923a08, 0x1193ce1a10, 0x12fb923a08, 0x120a0a7c10]

def area1 : Nat := 0xfbfefbafbffffff3bf6ff827bdef9bff9dffbfeebf9bff67f0000000da7d29e00034dbfbff499cb7badebaec0006bfc29b

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1009058620, 0x1000e4e4ec, 0x139c76ac41, 0x11a2ae3a82,
   0x10122a0a93, 0x11b8016649, 0x103d5a0a93, 0x1001c9c849,
   0x1004ba0a92, 0x1002607292, 0x1338c5a892, 0x1122b61a10]

def area2 : Nat := 0xd4b5407d4bc00000028219ffc00084be7ffb6d6dbddcfe109cdffd3ff8ffd7f59d7d7f75ffc3ff5fff7ffdffd7ffdffd3f

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x10dc7a9c08, 0x105ace5c49, 0x1033321a10, 0x1390007292,
   0x1192b61a10, 0x1029058620, 0xcb9a892, 0x1054f98620,
   0x117ab61a10]

def area3 : Nat := 0xd5fd6d77be786fffff97d0003efb2be767de5f796d79e7bbf715dcfff1fc000828dcc773fdcff800c000735dcfff3fdc57

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| area3)) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join checked3))

end Seven.GateStar.Joint.F1056

namespace Seven.GateStar.Bank

theorem r004443234 : AllLabels ⟨0,0,4⟩ ⟨4,4,3⟩ ⟨2,3,4⟩ :=
  Masks.labels Hubs004N.fits Hubs443F.fits Hubs234F.fits Hubs004N.sound Hubs443F.sound Hubs234F.sound Joint.F1056.complete.read

end Seven.GateStar.Bank
