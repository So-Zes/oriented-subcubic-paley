module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs341FSound
public import Draft.Core.GateRowsData.Hubs420FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F514

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs341F.chart Hubs420F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x11b2ea0adf, 0x132cf16660, 0x156c865c88, 0x11d40d2416,
   0x13b4b49227, 0x11dabdd82c, 0x11cace0adf, 0x1013065c88,
   0x100c316660, 0x18d83d2434, 0x155879d868, 0x18d8212434]

def area0 : Nat := 0x288c4085ed4371a10ee932da29c20e96e71386665974bef2100280047084000d984441fde5864518693899ac6544028000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x10851410a6, 0x1402981088, 0x1204084060, 0x11cd1420df,
   0x1099660adf, 0x159c865c88, 0x133cf16660, 0x2034d941d868,
   0x20c7e35d2434, 0x124881d868, 0x222579bc92c9, 0x11ea604102]

def area1 : Nat := 0x80050001c50400e41c20000011051843c03a20c20014100015e9ae5c0001a630083148dfa6908dd22968458065c4eb8a03

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1082786cdf, 0x139ca410a6, 0x10bcd4ca60, 0x16799440a6,
   0x10444d9488, 0x118c452416, 0x11b2bde816, 0x13f268b22c,
   0x11d40cf427, 0x1014a45ca6, 0x1144a410a6, 0x10c2604102]

def area2 : Nat := 0x6b08c9400888c2004088429800002008b50001080428888966b1ef970003a4600004100000000c910a867258f956803f47

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1080820488, 0x108b7d6660, 0x120c99e816, 0x11cc452416,
   0x11ca4cf427, 0x11b4865c88, 0x100b44a0a6, 0x12c28d2416,
   0x112041e834, 0x10b880b268, 0x11d24c9227, 0x117020f4c9]

def area3 : Nat := 0x6b18db8e7843003925f2920208006700c610c01f6de5afffd7844000100321200010019c1c00458418007004e500410000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x16acb22688, 0x129be93cdf, 0x13725a6a60, 0x201518412434,
   0x1492981088, 0x124c084060, 0x159d29bea6, 0x186398ca60,
   0x23b1b0ba5c88, 0x1608f59488, 0x2363385d6660, 0x2391b8920adf]

def area4 : Nat := 0x1401000000000006100000000080000018404000000421e43b754b96fe32d47fc772802f37ec7f92e795fe72dd70000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x13195df82c, 0x1082604102, 0x1043ec2145, 0x11451604a6,
   0x122b7e5c88, 0x105a25b441, 0x10a905e89a, 0x10e165e89a,
   0x146141ae9a, 0x11a40d1216, 0x11d2bd2416, 0x11ccb4ba27]

def area5 : Nat := 0x400da243b660c0040fffe7b14b21d3475c06687ff9fb64ed0f38000238e0000000f084108080352100802000c00bbf

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x120bf0d016, 0x123269922c, 0x11a3ce8416, 0x1084f84060,
   0x1104941088, 0x14f4d5be60, 0x11c4b5d82c, 0x120995f82c,
   0x20b0895e2268, 0x11d3294227, 0x11cb268416, 0x11b00524a6]

def area6 : Nat := 0x5efa7fe042339a27080000d2219a4a28bca0102fba0523ffe0001d050432a012080ed00c30f6029802007bc0f040430c01

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x1754b8cac1, 0x1014ba0ac1, 0x1282a020c9, 0x10fb98f460]

def area7 : Nat := 0x400000000000000000000000000080008420000000000000000021d513000805ad400058464e5028008052940005004080

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : (((area0 ||| area1) ||| (area2 ||| area3)) ||| ((area4 ||| area5) ||| (area6 ||| area7))) = mask 392 := by decide +kernel
  exact covers ▸ (((checked0.join checked1).join (checked2.join checked3)).join ((checked4.join checked5).join (checked6.join checked7)))

end Seven.GateStar.Joint.F514

namespace Seven.GateStar.Bank

theorem r001341420 : AllLabels ⟨0,0,1⟩ ⟨3,4,1⟩ ⟨4,2,0⟩ :=
  Masks.labels Hubs001N.fits Hubs341F.fits Hubs420F.fits Hubs001N.sound Hubs341F.sound Hubs420F.sound Joint.F514.complete.read

end Seven.GateStar.Bank
