module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs121FSound
public import Draft.Core.GateRowsData.Hubs134FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1738

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs134F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc8e40da4e1d8b21f, 0xce1e078328ec6c0d, 0x65b157a2449824, 0x67ad25e2443e0d,
   0xd2deac23a130421f, 0xbd996c7489283e04, 0xd5196781f8d84404, 0xc6e2ef0461947e1a,
   0x66d31853896e91, 0x5e0c44f9c0981f, 0x63299489a87e19, 0x646da6aa71161f]

def area0 : Nat := 0x212a042456902005cb84aa10f172c569120c0000000000100408a024852a0000082142409a000000010040000668422

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6aaf8659fc8c29, 0xce1cab85b9e8ba0d, 0xd4a28d1511e0ec36, 0xc1de2bb381201a0a,
   0xc71becb3c16c6c10, 0xd3200c4461949013, 0xd1a46b7489a4b04c, 0xcf64712752a14c3c,
   0xcd95e903c1b8982f, 0xcade29c4c928340f, 0xbf5b2b1481c08c13, 0xca2250e53a692274]

def area1 : Nat := 0x401322800a043c000020c400000000004300820000c8a00204011020084163058e0000400121c00000000000000409

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x656ea6a2a8fc2b, 0x6a8f8659449825, 0x670de5b974a60d, 0x663057993c981f,
   0x65b205f2249821, 0x656a040928580f, 0x6531c86bc0de44, 0x5e69e451c0901f,
   0xcfe7b127a2247613, 0xd321ce149a441a0a, 0xca9d27e339302602, 0xd2e36a5489303e0d]

def area2 : Nat := 0x9de50090000208000000018e0000000008210c100989a41040240120064016802500020100108010056902501a60000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xcb640a32e950421f, 0xce1cead2407c340d, 0xcade0a24ca44fc28, 0xc4dd0e048918580d,
   0xd167ad2489601a0a, 0xc09d2c34a2042610, 0xc0dd46e299206016, 0x67100742448c1e,
   0x66cea579e8982e, 0x67b12449b8bc13, 0x697036d2e1220a, 0x67f0e752bcba14]

def area3 : Nat := 0x2008088000000012800000000088042000010800002008000048000000050013098000c00c001442689634890418024000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x6630679ad4a617, 0x672f868a344e1e, 0xc9a2ee95f1304413, 0xc41d4d454270cc13,
   0xd3a38df499f84e13, 0xcfdfaee6d2bc2813, 0xce18495260bc4a1f, 0xcf64ae0449b82c13,
   0xd3222f04a1b89831, 0xd1672e94c9b83e14, 0xcae29026a928420d, 0xd2e79237fbc0a821]

def area4 : Nat := 0x2f0852814400d0000000014c01280100100000053816508418008000108000000000001040000000000080087381000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0xcf20eee6aa444c0d, 0xcf604ea72a98bc4f, 0xd4670ff5ba24580a, 0xb555e90371305828,
   0xcb5d0d54894c4e18, 0xcf243006aaccdc58]

def area5 : Nat := 0x8200000000000000400102100000004000002400000001a0

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| (area1 ||| area2)) ||| (area3 ||| (area4 ||| area5)))

theorem complete : Covered exteriorArea :=
  ((checked0.join (checked1.join checked2)).join (checked3.join (checked4.join checked5)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨1,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨1,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1738

namespace Seven.GateStar.Bank

theorem r013134121 : AllLabels ⟨0,1,3⟩ ⟨1,3,4⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs134F.fits Hubs121F.fits Hubs013N.sound Hubs134F.sound Hubs121F.sound true 2 Joint.F1738.selected Joint.F1738.complete

end Seven.GateStar.Bank
