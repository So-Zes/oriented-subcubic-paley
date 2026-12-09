module

public import Draft.Core.GateRowsData.ScalarOrbit3x2532Join
public import Draft.Core.GateRowsData.BetaIrreducible11Book
public import Draft.Core.GateRowsData.BetaIrreducible11Expanded
public import Draft.Core.GateRowsData.BetaIrreducible18Book
public import Draft.Core.GateRowsData.BetaIrreducible18Expanded
public import Draft.Core.GateRowsData.BetaIrreducible7Book
public import Draft.Core.GateRowsData.BetaIrreducible7Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts38

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2532 : Scalars.Receipt GateBits.models[3]! 2532 beta1betaModes.m2532.bad :=
  ScalarOrbit3x2532.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible11Book.complete2532

def row2539_addresses : Array Nat := (wordBlock 9 60 0x4696cb4592c15cac552a14ca4512813c9c4d2612c763a1c8e06e361a8d06632188c05e2e168b0562a0c8602e160a8502610078381a0c058281208038180a04018080200 ++
      wordBlock 9 60 0x582410070301408ef773b5d8eb753a5d0e773395c8e367b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85ba813e9e4ea71369a4ca61269248a411e8e ++
      wordBlock 9 60 0x59a5d2c954a2391a8f45a291881401f8fe894421d0c854220d047d3e1109448249148e46211047c3d219007e3c150b05626148a04e23128902411068301c0201804000a ++
      wordBlock 9 60 0x70340c0702810060200800140b04822391b8c45e2714894462d158d46620dd71385c0df6f371b6d86bb59aad469b49a2da6cb4174bc5dae16eb95b2d564b1582b95eb4 ++
      wordBlock 9 60 0x5629554ab54aa14ea65228d42a246a3d1c793d9e8ee763a1d4e672389c0de6e369e0d86b351a4ce6833194c8602f978ba6331184b82b150b044211007c3a1c0f06c340c ++
      wordBlock 9 39 0x43e1d0a84c1e0d0482c22070d8642df90280c01fefe7dbf5e6f67d3e5f0f7793c5eaf4782ed74bc5bae570ad).toArray

theorem row2539_length : List.length BetaIrreducible18Expanded.m2539.bad = 339 := by decide +kernel

theorem row2539_window0 : Scalars.locatedWindow BetaIrreducible18Expanded.m2539.bad beta1betaModes.m2539.bad row2539_addresses 0 100 = true := by decide +kernel

theorem row2539_window1 : Scalars.locatedWindow BetaIrreducible18Expanded.m2539.bad beta1betaModes.m2539.bad row2539_addresses 100 100 = true := by decide +kernel

theorem row2539_window2 : Scalars.locatedWindow BetaIrreducible18Expanded.m2539.bad beta1betaModes.m2539.bad row2539_addresses 200 87 = true := by decide +kernel

theorem row2539_window3 : Scalars.locatedWindow BetaIrreducible18Expanded.m2539.bad beta1betaModes.m2539.bad row2539_addresses 287 52 = true := by decide +kernel

theorem row2539 : Scalars.Receipt GateBits.models[3]! 2539 beta1betaModes.m2539.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible18Modes.m2539) (expanded := BetaIrreducible18Expanded.m2539.bad)
    (ids := BetaPrefixes.p33) (addresses := row2539_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible18Book.complete2539
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2539_window0 row2539_window1) row2539_window2) row2539_window3); rw [row2539_length]; exact h))

def row2541_addresses : Array Nat := (wordBlock 9 60 0x4da6932984ba592a94499f4f86a349a0ce6632990c66230980be5e2e970b65a2c960ae211007c3c1d0e06c34190c05c2c150a04c24110803c1c0d0602c1404018080200 ++
      wordBlock 9 60 0x2c1e0d058240e04f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b3d9ccd5dae972b85bad96ab459ac962b057ab95aac55aa952a853a994aa451a8942a04fa793a9c ++
      wordBlock 9 60 0x50a813c9d4fa71369449a5524913c9e0ee763d9e8ea73391d0e270361bcdc6d35960ae592a158aa53291449248239188a4421908a04f27134984a25904803f048200e06 ++
      wordBlock 9 60 0x1188a35198e46e311780bf9fb007fbf1f2fb7d3b5d8eb753bddce873ba5cce57233196ca64b218ac461b0982c7633017ebe5eaf150a75329554a94ca6134974b28d44a4 ++
      wordBlock 9 60 0x4ca5d2ca25228d42a049a55289047a391a8c45a291288432150e8441a0902803f9f8ae592c0f07c3d1d8e872381b8bc5c2d160ac54361a8d06631180c85228138984a24 ++
      wordBlock 9 57 0x1168ac52271288c36210f8642e1d0885425d6ea77bb9daec73ba5d0e371385c0df6f375b8da6db65b0d76b341aad469b49a2a652aa952a853a753e9e4e26d309a).toArray

theorem row2541_length : List.length BetaIrreducible7Expanded.m2541.bad = 357 := by decide +kernel

theorem row2541_window0 : Scalars.locatedWindow BetaIrreducible7Expanded.m2541.bad beta1betaModes.m2541.bad row2541_addresses 0 100 = true := by decide +kernel

theorem row2541_window1 : Scalars.locatedWindow BetaIrreducible7Expanded.m2541.bad beta1betaModes.m2541.bad row2541_addresses 100 100 = true := by decide +kernel

theorem row2541_window2 : Scalars.locatedWindow BetaIrreducible7Expanded.m2541.bad beta1betaModes.m2541.bad row2541_addresses 200 87 = true := by decide +kernel

theorem row2541_window3 : Scalars.locatedWindow BetaIrreducible7Expanded.m2541.bad beta1betaModes.m2541.bad row2541_addresses 287 70 = true := by decide +kernel

theorem row2541 : Scalars.Receipt GateBits.models[3]! 2541 beta1betaModes.m2541.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible7Modes.m2541) (expanded := BetaIrreducible7Expanded.m2541.bad)
    (ids := BetaPrefixes.p33) (addresses := row2541_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible7Book.complete2541
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2541_window0 row2541_window1) row2541_window2) row2541_window3); rw [row2541_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts38
