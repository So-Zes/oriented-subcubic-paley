module

public import Draft.Core.GateRowsData.BetaIrreducible11Book
public import Draft.Core.GateRowsData.BetaIrreducible11Expanded
public import Draft.Core.GateRowsData.BetaIrreducible21Book
public import Draft.Core.GateRowsData.BetaIrreducible21Expanded
public import Draft.Core.GateRowsData.BetaIrreducible22Book
public import Draft.Core.GateRowsData.BetaIrreducible22Expanded
public import Draft.Core.GateRowsData.BetaIrreducible23Book
public import Draft.Core.GateRowsData.BetaIrreducible23Expanded
public import Draft.Core.GateRowsData.BetaIrreducible26Book
public import Draft.Core.GateRowsData.BetaIrreducible26Expanded
public import Draft.Core.GateRowsData.BetaIrreducible27Book
public import Draft.Core.GateRowsData.BetaIrreducible27Expanded
public import Draft.Core.GateRowsData.BetaIrreducible29Book
public import Draft.Core.GateRowsData.BetaIrreducible29Expanded
public import Draft.Core.GateRowsData.BetaIrreducible33Book
public import Draft.Core.GateRowsData.BetaIrreducible33Expanded
public import Draft.Core.GateRowsData.BetaIrreducible36Book
public import Draft.Core.GateRowsData.BetaIrreducible36Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts32

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2302_addresses : Array Nat := (wordBlock 9 60 0x4220d0481401fcfc7d3e1ecf4602f978ba5c2d968b2582b958aa5429948a250279389a4c2592892481c8e06e361a8c05e2e168701a0c058281208038180a04018080200 ++
      wordBlock 9 60 0x2210c8c32188d0662c0c05c2c150a06c341909848200f07046270481c0a03007fbf9fafc7dbe9f2f87bb61aed66ab51a6d268b419ece66b3196ca64a2d14894421d0c85 ++
      wordBlock 9 60 0x79bc9e2f077bb9daf57b3b1d6ea74ba192c76130580bf5bae972b86430d8cc5622ed7cbd5e1dcec74399d4e4793c1a0ce6c359a8d26532188e270379b8da66319848e45 ++
      wordBlock 9 60 0x4ea8540934a249229047a71368e4ba6932984b2352a8c210f882401f8e87a3c1d8ac4a241188854281489c4c210f8803c1d91c421f118943a1b0c85c2a110983c160cf4 ++
      wordBlock 9 54 0x2451f8f482431d8e46e35198bc622d158a38dc4e17039dccdf6f391cadd6e36db4d964ab56ab45b2cd52ab552b164a553a9950ae582bd629f4f29146a2).toArray

theorem row2302_length : List.length BetaIrreducible29Expanded.m2302.bad = 294 := by decide +kernel

theorem row2302_window0 : Scalars.locatedWindow BetaIrreducible29Expanded.m2302.bad beta1betaModes.m2302.bad row2302_addresses 0 100 = true := by decide +kernel

theorem row2302_window1 : Scalars.locatedWindow BetaIrreducible29Expanded.m2302.bad beta1betaModes.m2302.bad row2302_addresses 100 100 = true := by decide +kernel

theorem row2302_window2 : Scalars.locatedWindow BetaIrreducible29Expanded.m2302.bad beta1betaModes.m2302.bad row2302_addresses 200 87 = true := by decide +kernel

theorem row2302_window3 : Scalars.locatedWindow BetaIrreducible29Expanded.m2302.bad beta1betaModes.m2302.bad row2302_addresses 287 7 = true := by decide +kernel

theorem row2302 : Scalars.Receipt GateBits.models[3]! 2302 beta1betaModes.m2302.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible29Modes.m2302) (expanded := BetaIrreducible29Expanded.m2302.bad)
    (ids := BetaPrefixes.p331) (addresses := row2302_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible29Book.complete2302
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2302_window0 row2302_window1) row2302_window2) row2302_window3); rw [row2302_length]; exact h))

theorem row2305 : Scalars.Receipt GateBits.models[3]! 2305 beta1betaModes.m2305.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible21Modes.m2305) (expanded := BetaIrreducible21Expanded.m2305.bad)
    (ids := BetaPrefixes.p33) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible21Book.complete2305
    (by decide +kernel) (by decide +kernel)

def row2308_addresses : Array Nat := (wordBlock 9 60 0x48a40ee763a9d0e672389c0de6e369b0d66a349a0ce6632990c66230980b052289409e4e2210c7a3c1d8e872381b8d83a1c0d86832180b8581a0c058281208038180400 ++
      wordBlock 9 60 0xa8d429f4ea6d32974aa2d127b3c9cce17ebe5eaf176ba5cae16eb65aad166b258ac15eae56ab156aa54aa14ea652a9146a250a813e9e4ea71369a4ca612e964aa512692 ++
      wordBlock 9 60 0x44a290c85421f4f67a43a0d0282401fcfc7c3c9e0be572a958a853269308440208fc7c371b0e06631178d46832180b82a130883c2812080380a01b0d82bf5eaed72b75a ++
      wordBlock 9 60 0xa3d1a87429dcea6d3593496472499cc65f34994c25d2c954a25b2b94c9e6f2290c4a23108447e3b1b9047a391a8c45a29198bc56270f87436190b84c29108d47a39168c ++
      wordBlock 9 60 0x6731d8ac66230d84cd60b00bc592e970b45b2512c9247241148c361c0dc522d140b05627150984a2112080461f110780803bcde2ef76badd2e772aa54eb159abd5aab52 ++
      wordBlock 9 60 0x8241605037f405fb007e3fdf6f77d3d9f2f57c3d1e6f278b7dbcdd6e3b5e0ec77baddcea733a5cae87239dc6db6d361b2e270385aed46b355a4d368b4198cb6533d92c8 ++
      wordBlock 9 24 0xb8dc2df6eb6db2d56bb4da2cd67b2d92c762a452683409fcfa0f06).toArray

theorem row2308_length : List.length BetaIrreducible27Expanded.m2308.bad = 384 := by decide +kernel

theorem row2308_window0 : Scalars.locatedWindow BetaIrreducible27Expanded.m2308.bad beta1betaModes.m2308.bad row2308_addresses 0 100 = true := by decide +kernel

theorem row2308_window1 : Scalars.locatedWindow BetaIrreducible27Expanded.m2308.bad beta1betaModes.m2308.bad row2308_addresses 100 100 = true := by decide +kernel

theorem row2308_window2 : Scalars.locatedWindow BetaIrreducible27Expanded.m2308.bad beta1betaModes.m2308.bad row2308_addresses 200 87 = true := by decide +kernel

theorem row2308_window3 : Scalars.locatedWindow BetaIrreducible27Expanded.m2308.bad beta1betaModes.m2308.bad row2308_addresses 287 70 = true := by decide +kernel

theorem row2308_window4 : Scalars.locatedWindow BetaIrreducible27Expanded.m2308.bad beta1betaModes.m2308.bad row2308_addresses 357 27 = true := by decide +kernel

theorem row2308 : Scalars.Receipt GateBits.models[3]! 2308 beta1betaModes.m2308.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible27Modes.m2308) (expanded := BetaIrreducible27Expanded.m2308.bad)
    (ids := BetaPrefixes.p331) (addresses := row2308_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible27Book.complete2308
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2308_window0 row2308_window1) row2308_window2) row2308_window3) row2308_window4); rw [row2308_length]; exact h))

def row2314_addresses : Array Nat := (wordBlock 7 60 0x4e74f1a326058c14341030004284c382fdab362bd2a31a2c47ef9ebc76e9cb86ed95aa52911a24270d901e384880e182840608080 ++
      wordBlock 7 60 0x911e5496ed9d3b70e593062b97ad587d0162a5c911284c0800814103d7ab4dbb97aed3a9427ce830a04370e5b3776e9ab46695328 ++
      wordBlock 7 12 0xd19b3e4cb8f155ad325cd).toArray

theorem row2314_length : List.length BetaIrreducible23Expanded.m2314.bad = 132 := by decide +kernel

theorem row2314_window0 : Scalars.locatedWindow BetaIrreducible23Expanded.m2314.bad beta1betaModes.m2314.bad row2314_addresses 0 100 = true := by decide +kernel

theorem row2314_window1 : Scalars.locatedWindow BetaIrreducible23Expanded.m2314.bad beta1betaModes.m2314.bad row2314_addresses 100 32 = true := by decide +kernel

theorem row2314 : Scalars.Receipt GateBits.models[3]! 2314 beta1betaModes.m2314.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible23Modes.m2314) (expanded := BetaIrreducible23Expanded.m2314.bad)
    (ids := BetaPrefixes.p331) (addresses := row2314_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible23Book.complete2314
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row2314_window0 row2314_window1); rw [row2314_length]; exact h))

theorem row2324 : Scalars.Receipt GateBits.models[3]! 2324 beta1betaModes.m2324.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible33Modes.m2324) (expanded := BetaIrreducible33Expanded.m2324.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 2 3 0x24).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible33Book.complete2324
    (by decide +kernel) (by decide +kernel)

theorem row2326 : Scalars.Receipt GateBits.models[3]! 2326 beta1betaModes.m2326.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible26Modes.m2326) (expanded := BetaIrreducible26Expanded.m2326.bad)
    (ids := BetaPrefixes.p331) (addresses := (wordBlock 5 21 0x149b58a58a32720c70c1e929060).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible26Book.complete2326
    (by decide +kernel) (by decide +kernel)

theorem row2332 : Scalars.Receipt GateBits.models[3]! 2332 beta1betaModes.m2332.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible22Modes.m2332) (expanded := BetaIrreducible22Expanded.m2332.bad)
    (ids := BetaPrefixes.p331) (addresses := (wordBlock 6 42 0xa6085f75e71b619697144a2696292345038f34c0839d65544d22ca2481c6040).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible22Book.complete2332
    (by decide +kernel) (by decide +kernel)

def row2334_addresses : Array Nat := (wordBlock 8 60 0x1d1f1b050403807f7e7d7c7b7a796f6e6d6c6b6a6968676463626160434241403f3e3d3c3b302f2e2d2c2b2a292827240e0d0c0b0a09080706020100 ++
      wordBlock 8 60 0x1a191817161514131211100f999794959896929375767273787774707165636160625f5d5b5a5e5c58575938373433393a36353231251c202223211e ++
      wordBlock 8 42 0x8f918e8d8c908a8b8786858488898382816663606261545652535155504f4e494a47484c4d464b444526).toArray

theorem row2334_length : List.length BetaIrreducible11Expanded.m2334.bad = 162 := by decide +kernel

theorem row2334_window0 : Scalars.locatedWindow BetaIrreducible11Expanded.m2334.bad beta1betaModes.m2334.bad row2334_addresses 0 100 = true := by decide +kernel

theorem row2334_window1 : Scalars.locatedWindow BetaIrreducible11Expanded.m2334.bad beta1betaModes.m2334.bad row2334_addresses 100 62 = true := by decide +kernel

theorem row2334 : Scalars.Receipt GateBits.models[3]! 2334 beta1betaModes.m2334.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible11Modes.m2334) (expanded := BetaIrreducible11Expanded.m2334.bad)
    (ids := BetaPrefixes.p331) (addresses := row2334_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible11Book.complete2334
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row2334_window0 row2334_window1); rw [row2334_length]; exact h))

theorem row2354 : Scalars.Receipt GateBits.models[3]! 2354 beta1betaModes.m2354.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible36Modes.m2354) (expanded := BetaIrreducible36Expanded.m2354.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 2 3 0x18).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible36Book.complete2354
    (by decide +kernel) (by decide +kernel)

theorem row2356 : Scalars.Receipt GateBits.models[3]! 2356 beta1betaModes.m2356.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible29Modes.m2356) (expanded := BetaIrreducible29Expanded.m2356.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 5 21 0xe6b16f20e538c2850a92839840).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible29Book.complete2356
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.BetaScalarReceipts32
