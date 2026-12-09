module

public import Draft.Core.GateRowsData.BicliqueRectangle2619Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2619

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs12 : List Nat :=
  [0xd162afb67b1d44791b0c03c0a, 0xce628c65cadd227931928600f, 0xd05faec63b0d64632f8d4501e, 0xca5e6dc53a6d0480321286e0f,
   0xd120ef25ba61146c32138500d, 0xcf653006e36190b0359543013, 0xcbe46fb6b288f261290c8601f, 0xcf202c95ca38c8511807c3c19]

def area12 : Nat := 0x8200000800000100000000000000000004000002000000000000000002000000000001000000000

theorem checked12 : Covered area12 :=
  Masks.Cover.packed hubs12 (by decide +kernel)

def hubs13 : List Nat :=
  [0xd1e1cfd67b1d72663211c601e, 0xd062acf612e5006c200943410, 0xcd5f0f25d9bcd057278901409, 0xd1e530675a6d328e2f8cc5209,
   0xd0655246a2e4c863288b44e16, 0xd3a570b803c1d6b2331306024, 0xcc629016fb4d2a8a299384818, 0xd1e270d67adcf2351a0c05625]

def area13 : Nat := 0x8000000000000000000000000000000080000000000000000000004000000000003050000000000000101

theorem checked13 : Covered area13 :=
  Masks.Cover.packed hubs13 (by decide +kernel)

def hubs14 : List Nat :=
  [0xd06732569b218087319445018, 0xd1e00d469b153287379546a18, 0xcfa75026ab213c98401549618, 0xd1e00d46529d3a66321549818,
   0xca2250174b79a6a544a18a618]

def area14 : Nat := 0x2000000000000000000002002800000000000000000000000200000000000000000000000000000000000

theorem checked14 : Covered area14 :=
  Masks.Cover.packed hubs14 (by decide +kernel)

end Seven.GateStar.Joint.F2619
