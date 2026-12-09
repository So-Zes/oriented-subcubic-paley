module

public import Draft.Core.GateRowsData.ScalarOrbit1x1325Join
public import Draft.Core.GateRowsData.AlphaIrreducible14Book
public import Draft.Core.GateRowsData.AlphaIrreducible14Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts24

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1317_addresses : Array Nat := (wordBlock 9 60 0x47a391a8c45a2912884391c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc3a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200 ++
      wordBlock 9 60 0x93c9a4b2491c8a43208fc7a3b1c8dc6a33188bc5a2b1464b218ec662b1186c260b017ebe5eaf176ba5cae16eb65aad166b258ac15eae4da6932984ba592a9449a492290 ++
      wordBlock 9 60 0xc3e1b0b84c1e0b0380bfdfafb7cbddeaf378bbddaeb74b9dcae370b7dbadb6cb5d36994ba55269147a351689439dcea73389bcda6b3499cca633097cba5b2c95caa5328 ++
      wordBlock 9 60 0x3e9fcf67c3d1e4ee763c1d4e872398c4642e168b0562a180bc4c291409c4a241108c3e1e100840e060400806000081409acd5eab53a8d3e9b4ba4d1e8b43a0cfe2b1388 ++
      wordBlock 9 60 0x974ae550b85426111389446210f87436190682c1e09018040e04ff7f3edf4fc7ebe1f29d4e2a152ac56aad54a75328946a452a793ea050a1d128842a19088241a05007e ++
      wordBlock 9 60 0xb65aedd6dbb5d6e973b85bee571b55a6cf68b2d9ac963b1586c142a0d027f3e9ecf24b2694c9e512491c7e4121914723b1e8d46e2f168a456311998cc2653499cb6592f ++
      wordBlock 9 60 0x2c158ae552a14ca4512813c9c4d2612896482481810070080008050100fb9dbec75fadd5ea74fa5d1e873fb5d9c9647218fc662f1d8dcee7b379ccd6672d95cbe632993 ++
      wordBlock 9 60 0x75ba1c8e57339dc4e36f37dc2e06e375b4db6c365aed66934daad467b39a2d066b3196ca4421d126833998c86531988c2602f9bce26e381b4d66c351a4bc5d2e16cb459 ++
      wordBlock 9 60 0xac55ead55afd7a9f4eaa54ea551a846e351c8f4762f168cc622b14994c263339a4be5d2a95cb25b27944a64b268fc82492390c89deee76bb1eef67abd1e6f278bc1d4e9 ++
      wordBlock 9 51 0x73b9bcae4f238fc6e2f1387c2e0f2f99bedef037fbcddeeb73b8dbedb6bb4d9ecb63afd86bb5b72b8dc2df6cb5dbadb74b9ddaeb5bad576b959).toArray

theorem row1317_length : List.length AlphaIrreducible14Expanded.m1317.bad = 591 := by decide +kernel

theorem row1317_window0 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1317.bad alpha1betaModes.m1317.bad row1317_addresses 0 100 = true := by decide +kernel

theorem row1317_window1 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1317.bad alpha1betaModes.m1317.bad row1317_addresses 100 100 = true := by decide +kernel

theorem row1317_window2 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1317.bad alpha1betaModes.m1317.bad row1317_addresses 200 87 = true := by decide +kernel

theorem row1317_window3 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1317.bad alpha1betaModes.m1317.bad row1317_addresses 287 70 = true := by decide +kernel

theorem row1317_window4 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1317.bad alpha1betaModes.m1317.bad row1317_addresses 357 59 = true := by decide +kernel

theorem row1317_window5 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1317.bad alpha1betaModes.m1317.bad row1317_addresses 416 53 = true := by decide +kernel

theorem row1317_window6 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1317.bad alpha1betaModes.m1317.bad row1317_addresses 469 48 = true := by decide +kernel

theorem row1317_window7 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1317.bad alpha1betaModes.m1317.bad row1317_addresses 517 44 = true := by decide +kernel

theorem row1317_window8 : Scalars.locatedWindow AlphaIrreducible14Expanded.m1317.bad alpha1betaModes.m1317.bad row1317_addresses 561 30 = true := by decide +kernel

theorem row1317 : Scalars.Receipt GateBits.models[1]! 1317 alpha1betaModes.m1317.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible14Modes.m1317) (expanded := AlphaIrreducible14Expanded.m1317.bad)
    (ids := AlphaPrefixes.p31) (addresses := row1317_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible14Book.complete1317
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1317_window0 row1317_window1) row1317_window2) row1317_window3) row1317_window4) row1317_window5) row1317_window6) row1317_window7) row1317_window8); rw [row1317_length]; exact h))

theorem row1325 : Scalars.Receipt GateBits.models[1]! 1325 alpha1betaModes.m1325.bad :=
  ScalarOrbit1x1325.receipt (ids := AlphaPrefixes.p32)
    AlphaScalarPrefixes.p32 AlphaIrreducible14Book.complete1325

end Seven.GateSheet.AlphaScalarReceipts24
