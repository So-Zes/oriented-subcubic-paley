module

public import Draft.Core.GateRowsData.ScalarOrbit1x1067Join
public import Draft.Core.GateRowsData.ScalarOrbit1x1069Join
public import Draft.Core.GateRowsData.AlphaIrreducible11Book
public import Draft.Core.GateRowsData.AlphaIrreducible11Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts11

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1066_addresses : Array Nat := (wordBlock 8 60 0x7b5d5c5b5a595857564847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a29282726252423222111100f0e06050403020100 ++
      wordBlock 8 60 0x25212322201d1f1e0d0c0b0a090807c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0a5a4a3a2a1a09f9e9d9c8c8b8a898887838281807f7e7d7c ++
      wordBlock 8 60 0xa69b99989a97968685847e7d7c7b807f797a7778767574734f504e55545153524c494b4a4d3a342d2e2c2b2a3b3938363735323330312f2827292426 ++
      wordBlock 8 60 0x2d2e2b2c2a38393736352729282524262221231c191b1a17181615141312f4f3f2f1f0efeeedecebf7f8f6f5e8eae9e7e6e5e4afaeadacabaaa9a8a7 ++
      wordBlock 8 60 0xd5d4d3d2d1d0cecdcccbcac9c8c7c6c59592949391908f8e8d7c7b807f7e7d7172706f6e6d6c6b6465636a6968676661605f5e62343b333230312f3a ++
      wordBlock 8 15 0xe3e2e1e0dfdddedcdbdad8d9d7d6cf).toArray

theorem row1066_length : List.length AlphaIrreducible11Expanded.m1066.bad = 315 := by decide +kernel

theorem row1066_window0 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1066.bad alpha1betaModes.m1066.bad row1066_addresses 0 100 = true := by decide +kernel

theorem row1066_window1 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1066.bad alpha1betaModes.m1066.bad row1066_addresses 100 100 = true := by decide +kernel

theorem row1066_window2 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1066.bad alpha1betaModes.m1066.bad row1066_addresses 200 87 = true := by decide +kernel

theorem row1066_window3 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1066.bad alpha1betaModes.m1066.bad row1066_addresses 287 28 = true := by decide +kernel

theorem row1066 : Scalars.Receipt GateBits.models[1]! 1066 alpha1betaModes.m1066.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible11Modes.m1066) (expanded := AlphaIrreducible11Expanded.m1066.bad)
    (ids := AlphaPrefixes.p31) (addresses := row1066_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible11Book.complete1066
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1066_window0 row1066_window1) row1066_window2) row1066_window3); rw [row1066_length]; exact h))

theorem row1067 : Scalars.Receipt GateBits.models[1]! 1067 alpha1betaModes.m1067.bad :=
  ScalarOrbit1x1067.receipt (ids := AlphaPrefixes.p32)
    AlphaScalarPrefixes.p32 AlphaIrreducible11Book.complete1067

theorem row1069 : Scalars.Receipt GateBits.models[1]! 1069 alpha1betaModes.m1069.bad :=
  ScalarOrbit1x1069.receipt (ids := AlphaPrefixes.p312)
    AlphaScalarPrefixes.p312 AlphaIrreducible11Book.complete1069

end Seven.GateSheet.AlphaScalarReceipts11
