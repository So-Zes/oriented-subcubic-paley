module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs033FSound
public import Draft.Core.GateRowsData.Hubs345NSound
public import Draft.Core.GateRowsData.Hubs442FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3334

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs033F.chart Hubs442F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x86d62a5468de920c, 0x1040347ef0952821611, 0x10407d96784ac529a0c, 0x111035bd3875174fc0c,
   0x1080bdb3239bac5120c, 0x23f9187cb0f482128fc0c, 0x10c8354b222650d120c, 0x1084c5b72551128fc0c,
   0x13728cb6506d29cfc0c, 0xcde7a5d6d29cfc0c, 0x1069b20923a22359611, 0x10814a633d51128fc0c]

def area0 : Nat := 0x2081d85777e00844808200000

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x21b15a34b14c652c26217, 0x8993cca952c61611, 0x8be26654ac129a0c, 0x109a094344468de920c,
   0xaf4fc92a6a718a11, 0xc287e495fc48cc0c, 0xb5263226dd094e0c, 0x1041b040ea26c8d4e0c,
   0x10688a6ab72f29cfc0c, 0x83515434f179b017, 0x9162f005bb6e8e11, 0x94a6f4491a194e0c]

def area1 : Nat := 0x4200481d4c45800a00068

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x11f87c44b1329169a0c, 0x84522b33c0de920c, 0xc11424c31ba97e0c, 0x9426f4491a194e0c,
   0x90600b797b48a419, 0x8a4b1434f179b017, 0x11f9be2e5fa22dd9611, 0x12a1426edb5148cfc0c,
   0x84cdc58a22359611, 0xcbc6af053c529a0c, 0x11f8bddcb0329169a0c, 0x9fa0054a1b292217]

def area2 : Nat := 0xc4300a0000020003007a1700

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x10c08826b1468de920c, 0x8fd32584e3161411, 0x8fdf0f08919a920c, 0x10c9bca0f451128fc0c,
   0x951d93578128fc0c, 0x20d0f861633575174fc0c, 0x104064d858a22359611, 0x8207f1233132920c,
   0x951d4ee952c61611, 0x92522774ac129a0c, 0x1041dc99132c2359611, 0x106c022e5fa22dd9611]

def area3 : Nat := 0x3754518c0001368c24288000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xc10f0b1771169a0c, 0x9298a455fc48cc0c, 0x112888b08d952822817, 0x10687c603f7b2c5d419,
   0xa346683a6a718a11, 0x10687e7aea51174fc0c, 0x8acde5091a194e0c, 0x10b9143e789c2c5160c,
   0xbfd8f1233132920c, 0x8d66ebd26448cc0c, 0xaf86683a6a718a11, 0xc398a455fc48cc0c]

def area4 : Nat := 0xe0000002e2928072d8017

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x9e8b1434f179b017, 0x9dc93132c2359611, 0xcadd3448a2f4cc0c, 0x9f8228d4a932920c,
   0x11f8c624c752932920c, 0xa46174c19a9cfc0c, 0x1188b66f0b7829cfc0c]

def area5 : Nat := 0x1a1e0000000200404f008e880

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5))) = mask 98 := by decide +kernel
  exact covers ▸ ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

end Seven.GateStar.Joint.F3334

namespace Seven.GateStar.Bank

theorem r345033442 : AllLabels ⟨3,4,5⟩ ⟨0,3,3⟩ ⟨4,4,2⟩ :=
  Masks.labels Hubs345N.fits Hubs033F.fits Hubs442F.fits Hubs345N.sound Hubs033F.sound Hubs442F.sound Joint.F3334.complete.read

end Seven.GateStar.Bank
