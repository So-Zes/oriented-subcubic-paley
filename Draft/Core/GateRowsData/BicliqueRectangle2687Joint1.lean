module

public import Draft.Core.GateRowsData.BicliqueRectangle2687Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2687

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs4 : List Nat :=
  [0x6732e62ae56279371446026, 0x666d658a891c63259245020, 0x69adc6020cd464220cc3610, 0x624d75fa78f0682909c3009,
   0x69d298ac09b6c35b9002c0a, 0x69d3d86bed4c9b4017c5814, 0x68b3691c359ec34c2184e21, 0x6670d7b3c9b6a2278c8500a]

def area4 : Nat := 0x20000000000000000000000000000000002090000000000000000000000020000100000000880082000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0x657157a3399079209004c0b, 0x5f0f24da090059228c8360f, 0x66ccf66265067a321545e1e, 0x648f675a8cd44f1b884300c,
   0x69d157ebada699479e4601f, 0x67ed35ca651e7936944600a, 0x69d2f91c598299361004a18, 0x69b338b41186943c97c5018]

def area5 : Nat := 0x841800010000000000000000000000000000220004000000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x675398abdde4cc5c9e4c630, 0x6893386ba9a6ca5fa50a228, 0x66529792d5448a3c95c6630, 0x6890d7dbc9469b2a9308828,
   0x691398ac3602f26026cc828, 0x689298b435f2a73517c6428, 0x69ccf61a510065229005a1b, 0x69d2886b3d9483401005e29]

def area6 : Nat := 0x80000000000000000008200200900004008000000

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x61af967b398680200d84c1a, 0x66716822ed2a7a2f90c501d, 0x62acd6430d4e9b339208026, 0x69d479b31d36904010c641b,
   0x66d1586bfdd0cf3f9906e2f, 0x6792486b513a9945200d427, 0x6752b90b71a8cf61ae4a216, 0x69d418b3e1746a30944802c]

def area7 : Nat := 0x800000000c01020840200

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

end Seven.GateStar.Joint.F2687
