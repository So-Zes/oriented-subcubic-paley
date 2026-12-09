module

public import Draft.Core.GateRowsData.ScalarOrbit3x2548Join
public import Draft.Core.GateRowsData.BetaIrreducible21Book
public import Draft.Core.GateRowsData.BetaIrreducible21Expanded
public import Draft.Core.GateRowsData.BetaIrreducible3Book
public import Draft.Core.GateRowsData.BetaIrreducible3Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts40

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2547_addresses : Array Nat := (wordBlock 9 60 0x33998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c25884401f0f074381b0d06430170b054281309044200f058281208038180a04018080200 ++
      wordBlock 9 60 0x8642e150280c01fefe7ebf1f6fa7cbe1eef66bb59aad469af97abc5dae972b85bad96ab459ac962b057ab95aac55a0d0481401fcfc7d3e1ecf4793c1dcec75359a8d268 ++
      wordBlock 9 60 0x2793096562a948a24e2691894492411c7242229108641200fc7a3c1d8e87c380703418060401c08020001406019047e3d1d8e46e35198c45e2d158a44e25118843e1d0d ++
      wordBlock 9 60 0x78b49a0cf67335a2cc653218ecb64b1988c3613058ac05faa952a85329d48a35127540a14fa7938a5391d0e671379b8d87036984ba592b960c4602f17cb85b2d150a650 ++
      wordBlock 9 60 0x158b454291409c5826120884607030200405008100003aad529f4ea6d4aa751a852e9147a4d168d44a1d0a994aa0cfe81098441e0d058240deef67dbe9f2f87abd1e6f2 ++
      wordBlock 9 60 0x6c25d369a4c2652c954a24d24914823d1a8e4622d14894421d0a8443174c45c2d16cc2592c15cc05e2f9409e562a9389a54299309652288dc6c351a0cc4a31190c05e2e ++
      wordBlock 9 60 0x9e4ee7d3d9d4e671379b4ce6531984ba5f2c96cae6b34954a2532793496472292485f2f87bbd9f6fa783bddaee763add2e873b99d4d972b89c2e471b71c0df6f375b6da).toArray

theorem row2547_length : List.length BetaIrreducible3Expanded.m2547.bad = 420 := by decide +kernel

theorem row2547_window0 : Scalars.locatedWindow BetaIrreducible3Expanded.m2547.bad beta1betaModes.m2547.bad row2547_addresses 0 100 = true := by decide +kernel

theorem row2547_window1 : Scalars.locatedWindow BetaIrreducible3Expanded.m2547.bad beta1betaModes.m2547.bad row2547_addresses 100 100 = true := by decide +kernel

theorem row2547_window2 : Scalars.locatedWindow BetaIrreducible3Expanded.m2547.bad beta1betaModes.m2547.bad row2547_addresses 200 87 = true := by decide +kernel

theorem row2547_window3 : Scalars.locatedWindow BetaIrreducible3Expanded.m2547.bad beta1betaModes.m2547.bad row2547_addresses 287 70 = true := by decide +kernel

theorem row2547_window4 : Scalars.locatedWindow BetaIrreducible3Expanded.m2547.bad beta1betaModes.m2547.bad row2547_addresses 357 59 = true := by decide +kernel

theorem row2547_window5 : Scalars.locatedWindow BetaIrreducible3Expanded.m2547.bad beta1betaModes.m2547.bad row2547_addresses 416 4 = true := by decide +kernel

theorem row2547 : Scalars.Receipt GateBits.models[3]! 2547 beta1betaModes.m2547.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible3Modes.m2547) (expanded := BetaIrreducible3Expanded.m2547.bad)
    (ids := BetaPrefixes.p33) (addresses := row2547_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible3Book.complete2547
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2547_window0 row2547_window1) row2547_window2) row2547_window3) row2547_window4) row2547_window5); rw [row2547_length]; exact h))

theorem row2548 : Scalars.Receipt GateBits.models[3]! 2548 beta1betaModes.m2548.bad :=
  ScalarOrbit3x2548.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible21Book.complete2548

end Seven.GateSheet.BetaScalarReceipts40
