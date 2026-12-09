module

public import Draft.Core.GateRowsData.BicliqueRectangle2676Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2676

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs4 : List Nat :=
  [0x6470f68a1cc640198983e19, 0x68321672952a832a9106a33, 0x678fe7b3c9a2c662ae50645, 0x62efe6b31572863e9b8ba47,
   0x6910c68b214c9c4c1549e2d, 0x33792439d66b2e8c8440f, 0x2f86b2fd3a6e2c11c5e22, 0x32983c05bac5471104c22]

def area4 : Nat := 0x4000100000000000080000000800044000200000000000000400010920080000000000066

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x3459c3e1708d371808e22, 0x33d7cb619cb9511609c2f, 0x32892401e0d65ba0cd81b, 0x348873fdaccd3c190aa2f,
   0x301783217ca73c9388626, 0x3487f3c1acb94898c8e35, 0x33d7dbd9d6a74f9783a09, 0x3387f3e18487238d4440a]

def area5 : Nat := 0x40000002000400000000020000000000000400000200000000000100a04000014000000021000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x323753296079228cc1e0c, 0x34c89425e6dd4c238de1e, 0x33a89bc98eb94b9608e0c, 0x333893c1aeb9250cc5c13,
   0x33a993294c8e3d9384c1e, 0x34a9c411f0f263ad4f20c, 0x3238b3adbcb14c990b80a, 0x348672892a913c9605616]

def area6 : Nat := 0x8400000040000000000000000021000203000000000000000

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x339753157c79298cc5a0b, 0x34a98c25f0b14891c6a26, 0x34398c25308f359408e25, 0x33a97c11eef35d1e4ca53,
   0x32a8b3f9e4d763add024c, 0x699417f3c94a98271104a0f, 0x68729924414a81359543c19, 0x6731460a50f26d2e0cc5212]

def area7 : Nat := 0x400000002000000000001000000000008800000000000400040000000440000028000100010000

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

end Seven.GateStar.Joint.F2676
