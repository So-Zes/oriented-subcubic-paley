module

public import Draft.Core.GateRowsData.ScalarOrbit1x1119Join
public import Draft.Core.GateRowsData.AlphaIrreducible12Book
public import Draft.Core.GateRowsData.AlphaIrreducible12Expanded
public import Draft.Core.GateRowsData.AlphaIrreducible13Book
public import Draft.Core.GateRowsData.AlphaIrreducible13Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts22

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1119 : Scalars.Receipt GateBits.models[1]! 1119 alpha1betaModes.m1119.bad :=
  ScalarOrbit1x1119.receipt (ids := AlphaPrefixes.p311)
    AlphaScalarPrefixes.p311 AlphaIrreducible12Book.complete1119

def row1125_addresses : Array Nat := (wordBlock 8 60 0x84838281807f7e7d7c7b7a797877636261605f5e5d5c5b5a595857565554535251302f2e2d2c2b2a2928271a191817161514131211100f0504030200 ++
      wordBlock 8 60 0xb3b2b8b6b4b1b0afaeadac737471706f7576726e6d696a6b6c6867666564504d4c494e4f4b4a4847242526211f1d2322201e1c1b0e0d0c0b01878685 ++
      wordBlock 8 60 0x9da19cabaaa9a89b95969a999497989392918d8e8f908b8c8a888942464541403f44433e3d3a393c34383337363235313b0807090a06b9bcbbbab7b5 ++
      wordBlock 8 9 0xa6a7a5a4a0a39f9ea2).toArray

theorem row1125_length : List.length AlphaIrreducible12Expanded.m1125.bad = 189 := by decide +kernel

theorem row1125_window0 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1125.bad alpha1betaModes.m1125.bad row1125_addresses 0 100 = true := by decide +kernel

theorem row1125_window1 : Scalars.locatedWindow AlphaIrreducible12Expanded.m1125.bad alpha1betaModes.m1125.bad row1125_addresses 100 89 = true := by decide +kernel

theorem row1125 : Scalars.Receipt GateBits.models[1]! 1125 alpha1betaModes.m1125.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible12Modes.m1125) (expanded := AlphaIrreducible12Expanded.m1125.bad)
    (ids := AlphaPrefixes.p32) (addresses := row1125_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible12Book.complete1125
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1125_window0 row1125_window1); rw [row1125_length]; exact h))

theorem row1136 : Scalars.Receipt GateBits.models[1]! 1136 alpha1betaModes.m1136.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible13Modes.m1136) (expanded := AlphaIrreducible13Expanded.m1136.bad)
    (ids := AlphaPrefixes.p0) (addresses := (wordBlock 5 60 0x21cc5188205250b942337b9aca5eb600c415250b398a4bdab49ca307b9ac5a928398a418820 ++
      wordBlock 5 12 0x731afa5eb69ca30).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible13Book.complete1136
    (by decide +kernel) (by decide +kernel)

theorem row1138 : Scalars.Receipt GateBits.models[1]! 1138 alpha1betaModes.m1138.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible13Modes.m1138) (expanded := AlphaIrreducible13Expanded.m1138.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 3 6 0x29898).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible13Book.complete1138
    (by decide +kernel) (by decide +kernel)

theorem row1140 : Scalars.Receipt GateBits.models[1]! 1140 alpha1betaModes.m1140.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible13Modes.m1140) (expanded := AlphaIrreducible13Expanded.m1140.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible13Book.complete1140
    (by decide +kernel) (by decide +kernel)

theorem row1144 : Scalars.Receipt GateBits.models[1]! 1144 alpha1betaModes.m1144.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible13Modes.m1144) (expanded := AlphaIrreducible13Expanded.m1144.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 6 54 0xd74cf2c6fc1e7514d240f34e0c2badb2baa9a207da6585565171059e69648e285c6cc2ca2481c6040).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible13Book.complete1144
    (by decide +kernel) (by decide +kernel)

theorem row1146 : Scalars.Receipt GateBits.models[1]! 1146 alpha1betaModes.m1146.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible13Modes.m1146) (expanded := AlphaIrreducible13Expanded.m1146.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 5 18 0x1cf51d0284565305ac49060).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible13Book.complete1146
    (by decide +kernel) (by decide +kernel)

theorem row1152 : Scalars.Receipt GateBits.models[1]! 1152 alpha1betaModes.m1152.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible13Modes.m1152) (expanded := AlphaIrreducible13Expanded.m1152.bad)
    (ids := AlphaPrefixes.p0) (addresses := (wordBlock 4 36 0x67ab983210548976ab105432ba9876543210).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible13Book.complete1152
    (by decide +kernel) (by decide +kernel)

theorem row1162 : Scalars.Receipt GateBits.models[1]! 1162 alpha1betaModes.m1162.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible13Modes.m1162) (expanded := AlphaIrreducible13Expanded.m1162.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 4 12 0xba3298547610).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible13Book.complete1162
    (by decide +kernel) (by decide +kernel)

theorem row1164 : Scalars.Receipt GateBits.models[1]! 1164 alpha1betaModes.m1164.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible13Modes.m1164) (expanded := AlphaIrreducible13Expanded.m1164.bad)
    (ids := AlphaPrefixes.p31) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible13Book.complete1164
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.AlphaScalarReceipts22
