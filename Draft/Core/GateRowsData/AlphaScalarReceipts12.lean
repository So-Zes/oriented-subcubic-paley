module

public import Draft.Core.GateRowsData.ScalarOrbit1x1075Join
public import Draft.Core.GateRowsData.AlphaIrreducible11Book
public import Draft.Core.GateRowsData.AlphaIrreducible11Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts12

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1075 : Scalars.Receipt GateBits.models[1]! 1075 alpha1betaModes.m1075.bad :=
  ScalarOrbit1x1075.receipt (ids := AlphaPrefixes.p311)
    AlphaScalarPrefixes.p311 AlphaIrreducible11Book.complete1075

def row1077_addresses : Array Nat := (wordBlock 9 60 0x2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8426128904622108803e1e0e870361a0c8602e160a8502612088401e0e068300e04018080200 ++
      wordBlock 9 60 0x8bc5a2b1489c4a231087c3a1b0c85c2a130883c1a0b0481c0a03007fbf9fafc7dbe9f2f87bbd9bcdd6e36db4d966b3196ca64b218ec662b1186c260b00c4613017cbc5d ++
      wordBlock 9 60 0x5729d4ca55228d44a050a7c783b1d0e47037190c4602f168b05641200fc7c3d1b0d468331709c522a1402c0c0500800054ca5d2a9348a3d1a8b44a1d0a83409fcfa3318 ++
      wordBlock 9 60 0x994ce633093ca243208fc7a451d8e46e352491bc9e2f07abd1e6d76b34da4d86ab51a2d067b3982c0612f56cb55a2cd5aac55aa952a85faf970b75e2ed74b958ac164af ++
      wordBlock 9 60 0x3e1ecf46d359b0f2783b9d8ea6a339a4d0743298cc866050241000010071b8cc4e2b1785c260f038ec461f0d82c04da693596cbe5d2b964aa532692ce26f3d9e4ee7539 ++
      wordBlock 9 60 0x763add4ef773b5c4e174ba1cee06fb99cae471b0184c149a793a9b4e249228f482391a9a4ca210e8c45a2912974b2612a9443215088341205007f3f1cce471371c0de7d ++
      wordBlock 9 51 0x5e6f17abb5deff7ebedd6f974b9dcaf771afd82bd70b7dbad96db5daabb5cb4da2cf66b2d92c75aadd66b162b0d4ea551a853eaf56a7536ab54).toArray

theorem row1077_length : List.length AlphaIrreducible11Expanded.m1077.bad = 411 := by decide +kernel

theorem row1077_window0 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1077.bad alpha1betaModes.m1077.bad row1077_addresses 0 100 = true := by decide +kernel

theorem row1077_window1 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1077.bad alpha1betaModes.m1077.bad row1077_addresses 100 100 = true := by decide +kernel

theorem row1077_window2 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1077.bad alpha1betaModes.m1077.bad row1077_addresses 200 87 = true := by decide +kernel

theorem row1077_window3 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1077.bad alpha1betaModes.m1077.bad row1077_addresses 287 70 = true := by decide +kernel

theorem row1077_window4 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1077.bad alpha1betaModes.m1077.bad row1077_addresses 357 54 = true := by decide +kernel

theorem row1077 : Scalars.Receipt GateBits.models[1]! 1077 alpha1betaModes.m1077.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible11Modes.m1077) (expanded := AlphaIrreducible11Expanded.m1077.bad)
    (ids := AlphaPrefixes.p32) (addresses := row1077_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible11Book.complete1077
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1077_window0 row1077_window1) row1077_window2) row1077_window3) row1077_window4); rw [row1077_length]; exact h))

def row1084_addresses : Array Nat := (wordBlock 9 60 0x349a0ce6632990c66230980be5e2e970b65a2c960ae562a950a652289409e4e26930964a24920562a148a04e14098482210078381a0c058281208038180a04018080200 ++
      wordBlock 9 60 0x582bd5cad562ad54a94ea71369a4ca612e964aa51269248a411e8e46a31168a44a210e8642a11068240a00fe7e3e9f0f67a3c9e0ee763a9d0e672389c0de6e369b0d66a ++
      wordBlock 9 60 0xa1d0a833499cca633097cba5b2c95caa53098441e0d058240e0501803d1e6f278bc1deee76bb1d6ea74ba1cee672b91c6e270b81bede6eb71b6da6cb61aed66aacd64b1 ++
      wordBlock 9 60 0x251188e44219144a24108803c1d0d87034261108c3e190c05c2c15000080364b1d8ac360afd7abb5cadd6ab358abd5aab54a9d4aa350a7d3a9b4ca5d2a9348a3d1a8b44 ++
      wordBlock 9 60 0x34198ce643298cc46130249229047a391a8640a00fc7f4221504833e9f0ea6f381b8da733a1c4e46c35964b0572b154a8512813c9c4d26124905f2f174b85b2d14ca44b ++
      wordBlock 9 60 0x7bbd9eae872381bede74b9dcce571b89c2d76b355badc6db69b2d86a34da4d16833d9ccd6632d94a35429d4ca55228942a04fa79188b4522510873d9e8f2783b9d8d469 ++
      wordBlock 9 60 0xd56a751a7d369771b5da6df6db3d96c749a3d1687419bcd6773999cc65f2d95cfe7a813f9f4f6793a9dce671369bcd6512793496472490c8a411f7e3edfefe7ebe9f2f8 ++
      wordBlock 9 60 0x3f9f8fa7c289409e4e26930be5e2e970b65a25928b2582b958aa5424920a65221104803f1f0e4703d1e0d46c331a0dc7631190e8602f170b458010000b61afd76b759ab ++
      wordBlock 9 60 0x602fd70be5eaf176ba5bae56cb55a1ecf4793c1dcec9248a411e8e469d4de70369b8e873389c8d86b4622d14894421cd46432988c6683499ccc61302190a844120d0081 ++
      wordBlock 9 60 0xb65c2d76ab45a6cd67b2c7a3b1c8bc6a37188cc5a2b1188452251387c3a1b0c85c29c8e971b89c2e87037dbce773395b4d96c35dacd56eb71b6c96230d84c16431d8cc5 ++
      wordBlock 9 39 0x6532792c8e431f8ec662f1589c46370f86c2e130782c0e02ff7ebedf2f378bbddaeb74b9dcae37bbd5bedd6d).toArray

theorem row1084_length : List.length AlphaIrreducible11Expanded.m1084.bad = 639 := by decide +kernel

theorem row1084_window0 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1084.bad alpha1betaModes.m1084.bad row1084_addresses 0 100 = true := by decide +kernel

theorem row1084_window1 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1084.bad alpha1betaModes.m1084.bad row1084_addresses 100 100 = true := by decide +kernel

theorem row1084_window2 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1084.bad alpha1betaModes.m1084.bad row1084_addresses 200 87 = true := by decide +kernel

theorem row1084_window3 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1084.bad alpha1betaModes.m1084.bad row1084_addresses 287 70 = true := by decide +kernel

theorem row1084_window4 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1084.bad alpha1betaModes.m1084.bad row1084_addresses 357 59 = true := by decide +kernel

theorem row1084_window5 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1084.bad alpha1betaModes.m1084.bad row1084_addresses 416 53 = true := by decide +kernel

theorem row1084_window6 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1084.bad alpha1betaModes.m1084.bad row1084_addresses 469 48 = true := by decide +kernel

theorem row1084_window7 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1084.bad alpha1betaModes.m1084.bad row1084_addresses 517 44 = true := by decide +kernel

theorem row1084_window8 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1084.bad alpha1betaModes.m1084.bad row1084_addresses 561 41 = true := by decide +kernel

theorem row1084_window9 : Scalars.locatedWindow AlphaIrreducible11Expanded.m1084.bad alpha1betaModes.m1084.bad row1084_addresses 602 37 = true := by decide +kernel

theorem row1084 : Scalars.Receipt GateBits.models[1]! 1084 alpha1betaModes.m1084.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible11Modes.m1084) (expanded := AlphaIrreducible11Expanded.m1084.bad)
    (ids := AlphaPrefixes.p31) (addresses := row1084_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible11Book.complete1084
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1084_window0 row1084_window1) row1084_window2) row1084_window3) row1084_window4) row1084_window5) row1084_window6) row1084_window7) row1084_window8) row1084_window9); rw [row1084_length]; exact h))

end Seven.GateSheet.AlphaScalarReceipts12
