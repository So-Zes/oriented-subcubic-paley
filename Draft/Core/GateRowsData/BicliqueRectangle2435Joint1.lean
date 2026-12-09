module

public import Draft.Core.GateRowsData.BicliqueRectangle2435Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x19bc8194a236964401f, 0x1893e1de993d9642409, 0x19ac89bcb833928240d, 0x194459acb83d0c82c0d,
   0x19fbe5e89d321385813, 0x19d4819094359644e1f, 0x1a5c2194c5401246008, 0x1a5c259eb44711c2408]

def area8 : Nat := 0x40000000210000000000000000800000082000000035850000000000000000000000000000000000000000000000000

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x1a5d1e12cf591948e2e, 0x1a7b312c893c99ca42e, 0x19d4399eb2470d85225, 0x19643dfef24d9e89a32,
   0x19b3e9e8c0539a4c855, 0x1a7d1e2ad264258f259, 0x19345de2c14f9e4aa3f, 0x1a43f5d4da4b2450643]

def area9 : Nat := 0x800400044080000000000000000000000002e04000000080020062000400b00

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

def hubs10 : List Nat :=
  [0x34da43e9acbe3c8c04c11]

def area10 : Nat := 0x20010000000000000000000000000100

theorem checked10 : Covered area10 :=
  Masks.Cover.packed hubs10 (by decide +kernel)

end Seven.GateStar.Joint.F2435
