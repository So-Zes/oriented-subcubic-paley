module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs103FSound
public import Draft.Core.GateRowsData.Hubs140FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1174

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs103F.chart Hubs140F.chart
abbrev Covered := Masks.Cover ⟨28,14,196⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x892489d, 0xa22825c, 0x85e909d, 0xaa64887,
   0x8fa7415, 0x93e7415, 0x8ea2c15, 0x9b55823,
   0x8e96415, 0x8d29edd, 0x9a21e5c, 0x91d8087]

def area0 : Nat := 0xd2c549182564b1129549510804859244421425509192c742153d54fd73cd4ed73fdcff51e5cf733ed4fd635c09912c14ed

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xb562cc0, 0x8b53a87, 0xb5d6a5c, 0x9414887,
   0x9d18023, 0xae5e215, 0x8e1ac23, 0x9a49c15,
   0x91cd62a, 0x9ac9c15, 0x939ac23, 0xb75645c]

def area1 : Nat := 0x25a09782140b7a2068b7225a085a2dc837804a096021008129bd6943bffeff7a5aefefbfbe96bbffcffe25a2de73bdab53

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x9cc044e, 0x8269e32, 0xb48d62a, 0xa84f223,
   0x9a4aa2a, 0xb995823, 0x8e9e415, 0x9bcaa2a,
   0x9958023, 0x8c9e415, 0x8ca9015, 0x8dd4823]

def area2 : Nat := 0xfdb9f6a358bf6e7dbb20afdb872afdabf6efdbb72a6928b4cfda82083da9842fda9768dda0728758b248fda82087da8000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x992022a, 0x8f58087, 0x935e415, 0xb54b815,
   0xb247aa4, 0x8f50e2a, 0xa80ac2a, 0x8f8f623,
   0xb94b815, 0x9d2342a, 0x9715823, 0x8ee2c15]

def area3 : Nat := 0xc63376ddef05a4c87329dd7b777ddcf0084c8615e596b1041c80735dc8755a4cd737fd5d9731ddce0184c9615e4c904001

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x8ca7415, 0x8251c32]

def area4 : Nat := 0x12404900240490124009012404900240490124009000004900000000000000000000000000000000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

theorem complete : Covered (mask 392) := by
  have covers : ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4))) = mask 392 := by decide +kernel
  exact covers ▸ ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

end Seven.GateStar.Joint.F1174

namespace Seven.GateStar.Bank

theorem r011103140 : AllLabels ⟨0,1,1⟩ ⟨1,0,3⟩ ⟨1,4,0⟩ :=
  Masks.labels Hubs011N.fits Hubs103F.fits Hubs140F.fits Hubs011N.sound Hubs103F.sound Hubs140F.sound Joint.F1174.complete.read

end Seven.GateStar.Bank
