module

public import Draft.Core.GateRowsData.AlphaIrreducible1Book
public import Draft.Core.GateRowsData.AlphaIrreducible1Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts1

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row316 : Scalars.Receipt GateBits.models[1]! 316 alpha1betaModes.m316.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible1Modes.m316) (expanded := AlphaIrreducible1Expanded.m316.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible1Book.complete316
    (by decide +kernel) (by decide +kernel)

theorem row318 : Scalars.Receipt GateBits.models[1]! 318 alpha1betaModes.m318.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible1Modes.m318) (expanded := AlphaIrreducible1Expanded.m318.bad)
    (ids := AlphaPrefixes.p0) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p0 AlphaIrreducible1Book.complete318
    (by decide +kernel) (by decide +kernel)

theorem row341 : Scalars.Receipt GateBits.models[1]! 341 alpha1betaModes.m341.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible1Modes.m341) (expanded := AlphaIrreducible1Expanded.m341.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 4 9 0x854732610).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible1Book.complete341
    (by decide +kernel) (by decide +kernel)

theorem row347 : Scalars.Receipt GateBits.models[1]! 347 alpha1betaModes.m347.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible1Modes.m347) (expanded := AlphaIrreducible1Expanded.m347.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 3 6 0x21a98).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible1Book.complete347
    (by decide +kernel) (by decide +kernel)

theorem row349 : Scalars.Receipt GateBits.models[1]! 349 alpha1betaModes.m349.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible1Modes.m349) (expanded := AlphaIrreducible1Expanded.m349.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 3 6 0x2a858).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible1Book.complete349
    (by decide +kernel) (by decide +kernel)

theorem row359 : Scalars.Receipt GateBits.models[1]! 359 alpha1betaModes.m359.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible1Modes.m359) (expanded := AlphaIrreducible1Expanded.m359.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 5 21 0x128c0e6216746a9684bdcc18820).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible1Book.complete359
    (by decide +kernel) (by decide +kernel)

theorem row364 : Scalars.Receipt GateBits.models[1]! 364 alpha1betaModes.m364.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible1Modes.m364) (expanded := AlphaIrreducible1Expanded.m364.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 5 30 0x22e4a0e65a883834e65a928285ec5a92839840).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible1Book.complete364
    (by decide +kernel) (by decide +kernel)

def row365_addresses : Array Nat := (wordBlock 8 60 0x2d2b3132302f2c2a29288f8e8b8a5f5e5d5c5b5a595857565554535251504544434241403f3e3d3c131211100f0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x25242327222120261f17161e1c1d1b1a1519181495948d8c888786858482818380897f7e7d7c7b7a4f4e4d4c4b4a484947463b3a393735343836332e ++
      wordBlock 8 30 0x93929190787776747573727170796f6e6d6c6b6a67666564636269616860).toArray

theorem row365_length : List.length AlphaIrreducible1Expanded.m365.bad = 150 := by decide +kernel

theorem row365_window0 : Scalars.locatedWindow AlphaIrreducible1Expanded.m365.bad alpha1betaModes.m365.bad row365_addresses 0 100 = true := by decide +kernel

theorem row365_window1 : Scalars.locatedWindow AlphaIrreducible1Expanded.m365.bad alpha1betaModes.m365.bad row365_addresses 100 50 = true := by decide +kernel

theorem row365 : Scalars.Receipt GateBits.models[1]! 365 alpha1betaModes.m365.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible1Modes.m365) (expanded := AlphaIrreducible1Expanded.m365.bad)
    (ids := AlphaPrefixes.p32) (addresses := row365_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible1Book.complete365
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row365_window0 row365_window1); rw [row365_length]; exact h))

def row367_addresses : Array Nat := (wordBlock 8 60 0xa9a6a599989791908f8e8d7f7e7d7c7b7a787776754d27262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a0908070605040300 ++
      wordBlock 8 60 0xa393929694958b8c88878a8979757776744b4a49484544434241402d2b2c2a294c47463e3d3c3a3b393836343337353132302f2e3f2802b8b5b4abaa ++
      wordBlock 8 60 0x9c8685838281848076757773595857567271706f6e6d55535452516c504f6a696668656764626160635f5e5d5b5c5a6b4e01bcb7b6b3b2b1a7a8a4a2 ++
      wordBlock 8 15 0xbbbab9b0afaeacad9fa1a09a9e9b9d).toArray

theorem row367_length : List.length AlphaIrreducible1Expanded.m367.bad = 195 := by decide +kernel

theorem row367_window0 : Scalars.locatedWindow AlphaIrreducible1Expanded.m367.bad alpha1betaModes.m367.bad row367_addresses 0 100 = true := by decide +kernel

theorem row367_window1 : Scalars.locatedWindow AlphaIrreducible1Expanded.m367.bad alpha1betaModes.m367.bad row367_addresses 100 95 = true := by decide +kernel

theorem row367 : Scalars.Receipt GateBits.models[1]! 367 alpha1betaModes.m367.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible1Modes.m367) (expanded := AlphaIrreducible1Expanded.m367.bad)
    (ids := AlphaPrefixes.p312) (addresses := row367_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p312 AlphaIrreducible1Book.complete367
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row367_window0 row367_window1); rw [row367_length]; exact h))

theorem row371 : Scalars.Receipt GateBits.models[1]! 371 alpha1betaModes.m371.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible1Modes.m371) (expanded := AlphaIrreducible1Expanded.m371.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 7 60 0x56a94294e9a84c952e3c88d364c38b120c0845ca132c549111e3880d19392a446890a03e78e9c3668c9816284880e182840608080 ++
      wordBlock 7 21 0x4f74edcbf7cf5e386cd5bb466c98315eb96ac).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible1Book.complete371
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.AlphaScalarReceipts1
