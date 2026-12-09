module

public import Draft.Core.GateRowsData.BicliqueRectangle1716Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F1716

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x1a6cba4a8a399185a1e, 0x185c15ccdc5da30520b, 0x19749626e052a40b229, 0x19545dd4aa489a88843,
   0x195449eae954a48c644, 0x19b3e1e6ea4f9f40601, 0x19bc55e6992b9300c02, 0x195c5d36913e95c0a04]

def area8 : Nat := 0x2080000000000000000000000000001000000100046090000000020000002020080000200000000004000000000000

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x1a24e21af3498a41001, 0x17abb14090240582001, 0x19545dd49b489105801, 0x19b3d9d49f409304e02,
   0x19bc55a295489302c04, 0x19bcae2edb4895c1804, 0x19347a1cf3631442008, 0x197439e8af4595c3c0a]

def area9 : Nat := 0x48090000001000000802040000000000000000804000000000000000000000000000400000000000000000000000000

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

def hubs10 : List Nat :=
  [0x1974117a89260bc3c0f, 0x19ecba4ae7569b4a60f, 0x1a1c95b4ac38164781e, 0x19c3d5d8ad4da489237,
   0x192c1570b34d9e8da59, 0x19fcda5cf469aed667a, 0x19f4ba411582bd0b24f]

def area10 : Nat := 0x800004001000000900200000000001000410000040000000001

theorem checked10 : Covered area10 :=
  Masks.Cover.packed hubs10 (by decide +kernel)

end Seven.GateStar.Joint.F1716
