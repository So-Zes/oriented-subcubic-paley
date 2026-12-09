module

public import Draft.Core.GateRowsData.ScalarOrbit3x1074Join
public import Draft.Core.GateRowsData.BetaIrreducible12Book
public import Draft.Core.GateRowsData.BetaIrreducible12Expanded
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

namespace Seven.GateSheet.BetaScalarReceipts8

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1074 : Scalars.Receipt GateBits.models[3]! 1074 beta1betaModes.m1074.bad :=
  ScalarOrbit3x1074.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible12Book.complete1074

def row1081_addresses : Array Nat := (wordBlock 8 60 0x7f7e6c6b6a695f5e5d5c5b5a595857565554535251504f4e4d4c4b2e2d2c2b2a2928191817161514131211100f0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x40302000b0a090501eae9e8e7e6e5e4dddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcca9a8a7a6a5a4a3a2a1908f8e8d8c8b8a89888786858483828180 ++
      wordBlock 8 60 0x9b9a9897969495917e807f7c7b7d7a6766656862646361605553515654524e504f4b4d4c4a49484746454427261b1a2524232120221e1f1d1c080706 ++
      wordBlock 8 60 0x34333032312f0403020b0a09010807060005fafdfefcfbf8f9e3dfe0e2e1ded5d4d2d1cfd7d6d3d0cccecdcbcac9c8c7c6c4c3c59ea09f9d93929c99 ++
      wordBlock 8 60 0xbbb6b9b8b7acabb5b3b4b2b1aeb0adafaa7f7e807877797674737275706f716e6d5356525551544f4e504c4b4d4342403f413e3d3c3b3a3938373536 ++
      wordBlock 8 33 0xf5f4f3f6f7f2f1eeecedeff0ebd2d1d7d6d0d5d4cfd3cdcccec2c1c0bfbebdbabc).toArray

theorem row1081_length : List.length BetaIrreducible18Expanded.m1081.bad = 333 := by decide +kernel

theorem row1081_window0 : Scalars.locatedWindow BetaIrreducible18Expanded.m1081.bad beta1betaModes.m1081.bad row1081_addresses 0 100 = true := by decide +kernel

theorem row1081_window1 : Scalars.locatedWindow BetaIrreducible18Expanded.m1081.bad beta1betaModes.m1081.bad row1081_addresses 100 100 = true := by decide +kernel

theorem row1081_window2 : Scalars.locatedWindow BetaIrreducible18Expanded.m1081.bad beta1betaModes.m1081.bad row1081_addresses 200 87 = true := by decide +kernel

theorem row1081_window3 : Scalars.locatedWindow BetaIrreducible18Expanded.m1081.bad beta1betaModes.m1081.bad row1081_addresses 287 46 = true := by decide +kernel

theorem row1081 : Scalars.Receipt GateBits.models[3]! 1081 beta1betaModes.m1081.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible18Modes.m1081) (expanded := BetaIrreducible18Expanded.m1081.bad)
    (ids := BetaPrefixes.p33) (addresses := row1081_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible18Book.complete1081
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1081_window0 row1081_window1) row1081_window2) row1081_window3); rw [row1081_length]; exact h))

def row1083_addresses : Array Nat := (wordBlock 9 60 0x3c1dcec753a198ca6431988c2602f978ba5c2d968b2582b958aa54168b0562a148a04e26128904622108802a14098482210078381a0c058281208038180a04018080200 ++
      wordBlock 9 60 0x82c12070280c01fefe7ebf1f6fa7cbe1eef67abd1e6cc65b2992c863b198ac461b0982c05fad166b258ac15eae56ab156aa54aa14ea652a9146a250a813e7d3e1ecf479 ++
      wordBlock 9 60 0x2b964b0542b154a652289409e4d26138964a249208e460f8783a1c0d86830190b858120803818160a020080005018064b2491c8a431288c421f0e86c32170a84c220f06 ++
      wordBlock 9 60 0x7b3c9e2f077bb9daec75ba9d2e67439dcabc5f2f576ba5cae16cb55ba994aa451a8942a04faa952a853a75389e4da5534994c25d2c73391c4de70371b4d06c359a8d267 ++
      wordBlock 9 60 0x1c8e06e361a8d06632180c45c2f03818160a0482004050081000039dcf6793a9cc823f1e8e46e3b188bc5a35198ac52270280c01ff0481bf5f8fe7a3cdeaf97dbe9f0f7 ++
      wordBlock 9 60 0x69b419ece693459aa250a813eaa54aa14ea652a91469349251228c4823d168e46a210e86452250a8441a09027f3f200b0572c954a8562190882401f914883e1e8ec743c ++
      wordBlock 9 54 0x26d379c4d26b3298cc25f2e99c9e4d2d964ae552994401ff0481c0a02fc7f3f5eef67c3d5e8f37cbedf4dc6db91c6e270b81bede6eb69b2d76c351acd5).toArray

theorem row1083_length : List.length BetaIrreducible7Expanded.m1083.bad = 414 := by decide +kernel

theorem row1083_window0 : Scalars.locatedWindow BetaIrreducible7Expanded.m1083.bad beta1betaModes.m1083.bad row1083_addresses 0 100 = true := by decide +kernel

theorem row1083_window1 : Scalars.locatedWindow BetaIrreducible7Expanded.m1083.bad beta1betaModes.m1083.bad row1083_addresses 100 100 = true := by decide +kernel

theorem row1083_window2 : Scalars.locatedWindow BetaIrreducible7Expanded.m1083.bad beta1betaModes.m1083.bad row1083_addresses 200 87 = true := by decide +kernel

theorem row1083_window3 : Scalars.locatedWindow BetaIrreducible7Expanded.m1083.bad beta1betaModes.m1083.bad row1083_addresses 287 70 = true := by decide +kernel

theorem row1083_window4 : Scalars.locatedWindow BetaIrreducible7Expanded.m1083.bad beta1betaModes.m1083.bad row1083_addresses 357 57 = true := by decide +kernel

theorem row1083 : Scalars.Receipt GateBits.models[3]! 1083 beta1betaModes.m1083.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible7Modes.m1083) (expanded := BetaIrreducible7Expanded.m1083.bad)
    (ids := BetaPrefixes.p33) (addresses := row1083_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible7Book.complete1083
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1083_window0 row1083_window1) row1083_window2) row1083_window3) row1083_window4); rw [row1083_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts8
