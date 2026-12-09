module

public import Draft.Core.GateSharedSuffix

@[expose] public section

/-! # Boundary masks for one slot of a shared signed suffix -/

namespace Seven.GateBits.Suffix021111Slot0

set_option maxRecDepth 30000
set_option maxHeartbeats 0


private def m0 : Nat := 0

private def m13 : Nat := intervalBits 38416 [(0, 1), (2, 2)]

private def m26 : Nat := intervalBits 38416 [(1, 1), (3, 2)]

private def m31 : Nat := intervalBits 38416 [(0, 5)]

private def m35 : Nat := intervalBits 38416 [(0, 2), (5, 1)]

private def m52 : Nat := intervalBits 38416 [(2, 1), (4, 2)]

private def m55 : Nat := intervalBits 38416 [(0, 3), (4, 2)]

private def m62 : Nat := intervalBits 38416 [(1, 5)]

private def m63 : Nat := intervalBits 38416 [(0, 6)]

private def m70 : Nat := intervalBits 38416 [(1, 2), (6, 1)]

private def m81 : Nat := intervalBits 38416 [(0, 1), (4, 1), (6, 1)]

private def m87 : Nat := intervalBits 38416 [(0, 3), (4, 1), (6, 1)]

private def m94 : Nat := intervalBits 38416 [(1, 4), (6, 1)]

private def m95 : Nat := intervalBits 38416 [(0, 5), (6, 1)]

private def m104 : Nat := intervalBits 38416 [(3, 1), (5, 2)]

private def m107 : Nat := intervalBits 38416 [(0, 2), (3, 1), (5, 2)]

private def m109 : Nat := intervalBits 38416 [(0, 1), (2, 2), (5, 2)]

private def m110 : Nat := intervalBits 38416 [(1, 3), (5, 2)]

private def m111 : Nat := intervalBits 38416 [(0, 4), (5, 2)]

private def m118 : Nat := intervalBits 38416 [(1, 2), (4, 3)]

private def m119 : Nat := intervalBits 38416 [(0, 3), (4, 3)]

private def m121 : Nat := intervalBits 38416 [(0, 1), (3, 4)]

private def m122 : Nat := intervalBits 38416 [(1, 1), (3, 4)]

private def m123 : Nat := intervalBits 38416 [(0, 2), (3, 4)]

private def m124 : Nat := intervalBits 38416 [(2, 5)]

private def m125 : Nat := intervalBits 38416 [(0, 1), (2, 5)]

def table : Array Nat := #[
  m0, m62, m94, m52, m118, m70, m26,
  m0, m125, m109, m124, m124, m104, m109,
  m0, m122, m123, m104, m121, m121, m122,
  m0, m55, m81, m55, m119, m81, m0,
  m0, m107, m110, m107, m111, m110, m104,
  m0, m13, m95, m0, m87, m87, m13,
  m0, m63, m31, m35, m35, m0, m31]

theorem fits : FitsColumn table [7, 14, 14, 14, 14] 0 .run true :=
  fits_stored_column (by decide +kernel)

end Seven.GateBits.Suffix021111Slot0
