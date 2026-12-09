module

public import Draft.Core.GateSharedSuffix

@[expose] public section

/-! # Boundary masks for one slot of a shared signed suffix -/

namespace Seven.GateBits.Suffix111111Slot0

set_option maxRecDepth 30000
set_option maxHeartbeats 0


private def m0 : Nat := 0

private def m1460 : Nat := intervalBits 38416 [(2, 1), (4, 2), (7, 2), (10, 1)]

private def m2920 : Nat := intervalBits 38416 [(3, 1), (5, 2), (8, 2), (11, 1)]

private def m4092 : Nat := intervalBits 38416 [(2, 10)]

private def m5713 : Nat := intervalBits 38416 [(0, 1), (4, 1), (6, 1), (9, 2), (12, 1)]

private def m6133 : Nat := intervalBits 38416 [(0, 1), (2, 1), (4, 7), (12, 1)]

private def m6342 : Nat := intervalBits 38416 [(1, 2), (6, 2), (11, 2)]

private def m7150 : Nat := intervalBits 38416 [(1, 3), (5, 5), (11, 2)]

private def m7670 : Nat := intervalBits 38416 [(1, 2), (4, 5), (10, 3)]

private def m7895 : Nat := intervalBits 38416 [(0, 3), (4, 1), (6, 2), (9, 4)]

private def m8057 : Nat := intervalBits 38416 [(0, 1), (3, 4), (8, 5)]

private def m8858 : Nat := intervalBits 38416 [(1, 1), (3, 2), (7, 1), (9, 1), (13, 1)]

private def m10174 : Nat := intervalBits 38416 [(1, 5), (7, 4), (13, 1)]

private def m11258 : Nat := intervalBits 38416 [(1, 1), (3, 7), (11, 1), (13, 1)]

private def m11299 : Nat := intervalBits 38416 [(0, 2), (5, 1), (10, 2), (13, 1)]

private def m11703 : Nat := intervalBits 38416 [(0, 3), (4, 2), (7, 2), (10, 2), (13, 1)]

private def m11963 : Nat := intervalBits 38416 [(0, 2), (3, 3), (7, 1), (9, 3), (13, 1)]

private def m12139 : Nat := intervalBits 38416 [(0, 2), (3, 1), (5, 2), (8, 4), (13, 1)]

private def m12557 : Nat := intervalBits 38416 [(0, 1), (2, 2), (8, 1), (12, 2)]

private def m13215 : Nat := intervalBits 38416 [(0, 5), (7, 3), (12, 2)]

private def m13757 : Nat := intervalBits 38416 [(0, 1), (2, 4), (7, 2), (10, 1), (12, 2)]

private def m14043 : Nat := intervalBits 38416 [(0, 2), (3, 2), (6, 2), (9, 2), (12, 2)]

private def m14173 : Nat := intervalBits 38416 [(0, 1), (2, 3), (6, 1), (8, 3), (12, 2)]

private def m14799 : Nat := intervalBits 38416 [(0, 4), (6, 3), (11, 3)]

private def m15070 : Nat := intervalBits 38416 [(1, 4), (6, 2), (9, 1), (11, 3)]

private def m15213 : Nat := intervalBits 38416 [(0, 1), (2, 2), (5, 2), (8, 2), (11, 3)]

private def m15591 : Nat := intervalBits 38416 [(0, 3), (5, 3), (10, 4)]

private def m15663 : Nat := intervalBits 38416 [(0, 4), (5, 1), (8, 1), (10, 4)]

private def m15987 : Nat := intervalBits 38416 [(0, 2), (4, 3), (9, 5)]

def table : Array Nat := #[
  m0, m15070, m7670, m8858, m10174, m1460, m6342,
  m12557, m0, m13757, m15213, m1460, m4092, m2920,
  m5713, m8858, m0, m11258, m14043, m2920, m8057,
  m15987, m11299, m1460, m0, m6133, m11703, m5713,
  m11299, m15591, m6342, m2920, m0, m12139, m7150,
  m14173, m6342, m14799, m12557, m5713, m0, m7895,
  m15663, m11963, m12557, m13215, m8858, m11299, m0]

theorem fits : FitsColumn table [14, 14, 14, 14, 14] 0 .mark false :=
  fits_stored_column (by decide +kernel)

end Seven.GateBits.Suffix111111Slot0
