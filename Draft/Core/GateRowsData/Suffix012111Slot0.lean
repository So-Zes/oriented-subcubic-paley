module

public import Draft.Core.GateSharedSuffix

@[expose] public section

/-! # Boundary masks for one slot of a shared signed suffix -/

namespace Seven.GateBits.Suffix012111Slot0

set_option maxRecDepth 30000
set_option maxHeartbeats 0


private def m0 : Nat := 0

private def m1 : Nat := intervalBits 134456 [(0, 1)]

private def m2 : Nat := intervalBits 134456 [(1, 1)]

private def m3 : Nat := intervalBits 134456 [(0, 2)]

def table : Array Nat := #[
  m0, m2, m2, m2, m2, m2, m2,
  m1, m0, m3, m1, m2, m2, m0,
  m1, m2, m0, m2, m3, m0, m1,
  m1, m1, m2, m0, m3, m3, m1,
  m1, m3, m2, m0, m0, m1, m2,
  m1, m2, m3, m1, m1, m0, m3,
  m1, m3, m1, m3, m2, m1, m0]

theorem fits : FitsColumn table [2, 49, 14, 14, 14] 0 .mark true :=
  fits_stored_column (by decide +kernel)

end Seven.GateBits.Suffix012111Slot0
