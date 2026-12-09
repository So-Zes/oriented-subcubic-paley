module

public import Draft.Core.GateRowsData.BetaIrreducible10Book
public import Draft.Core.GateRowsData.BetaIrreducible10Expanded
public import Draft.Core.GateRowsData.BetaIrreducible16Book
public import Draft.Core.GateRowsData.BetaIrreducible16Expanded
public import Draft.Core.GateRowsData.BetaIrreducible21Book
public import Draft.Core.GateRowsData.BetaIrreducible21Expanded
public import Draft.Core.GateRowsData.BetaIrreducible22Book
public import Draft.Core.GateRowsData.BetaIrreducible22Expanded
public import Draft.Core.GateRowsData.BetaIrreducible23Book
public import Draft.Core.GateRowsData.BetaIrreducible23Expanded
public import Draft.Core.GateRowsData.BetaIrreducible25Book
public import Draft.Core.GateRowsData.BetaIrreducible25Expanded
public import Draft.Core.GateRowsData.BetaIrreducible26Book
public import Draft.Core.GateRowsData.BetaIrreducible26Expanded
public import Draft.Core.GateRowsData.BetaIrreducible27Book
public import Draft.Core.GateRowsData.BetaIrreducible27Expanded
public import Draft.Core.GateRowsData.BetaIrreducible29Book
public import Draft.Core.GateRowsData.BetaIrreducible29Expanded
public import Draft.Core.GateRowsData.BetaIrreducible33Book
public import Draft.Core.GateRowsData.BetaIrreducible33Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts4

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row996 : Scalars.Receipt GateBits.models[3]! 996 beta1betaModes.m996.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible16Modes.m996) (expanded := BetaIrreducible16Expanded.m996.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 42 0xa5f7a071d6da5d6658542a269628e484c28b38d2419d44d24503c81c61440c0).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible16Book.complete996
    (by decide +kernel) (by decide +kernel)

theorem row1003 : Scalars.Receipt GateBits.models[3]! 1003 beta1betaModes.m1003.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible25Modes.m1003) (expanded := BetaIrreducible25Expanded.m1003.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 3 6 0x2c4c8).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible25Book.complete1003
    (by decide +kernel) (by decide +kernel)

def row1006_addresses : Array Nat := (wordBlock 9 60 0x48a411e8e46a31168a44a210e8642a110682409d8ea74399c8b85b2d164b0572b1549e4e2693096481007c3c1d0e06c34190c05c2c150a04c2411048200e06028100600 ++
      wordBlock 9 60 0x14c6612f974b6592b954a651279349649239146a33188bc5a2b1488b45a0cf6733598cb6532590c76331588c36130546a250a813e9e4ea71369a4ca612e964aa512692 ++
      wordBlock 9 60 0x5aac962ad57ab958b3582a556aa4220d048143214f07b3d1e4ee6e379b4e270351b0d65329144a05425114884323918803f1f0f484411e0e876391c0401c0d07830160a ++
      wordBlock 9 60 0x10806b156abd2a9f4ea6d329749aa556a752a8d4237219047e3d1d8e44a210e87c36190b8042a130883c160d0481c0604c05faf97abc5dae972b85bad968a7532a14aa4 ++
      wordBlock 9 60 0x6d38daad46bb65b0d36b349c4e170209028642a11067f3f1f4f88032998d26833990c6622e984c05f2f1246a361b8d0662e190c45a30178ac522a160a04e25120984622 ++
      wordBlock 9 57 0x146a451e793f9f4f683409dcea7344a2d0e853499cca6f389b4d626ff7f3f5f6fc7d3c1def97bbe1ecf579bd1e4f1753b9daec75ba5d0e773395c8df6eb71bcdb).toArray

theorem row1006_length : List.length BetaIrreducible29Expanded.m1006.bad = 357 := by decide +kernel

theorem row1006_window0 : Scalars.locatedWindow BetaIrreducible29Expanded.m1006.bad beta1betaModes.m1006.bad row1006_addresses 0 100 = true := by decide +kernel

theorem row1006_window1 : Scalars.locatedWindow BetaIrreducible29Expanded.m1006.bad beta1betaModes.m1006.bad row1006_addresses 100 100 = true := by decide +kernel

theorem row1006_window2 : Scalars.locatedWindow BetaIrreducible29Expanded.m1006.bad beta1betaModes.m1006.bad row1006_addresses 200 87 = true := by decide +kernel

theorem row1006_window3 : Scalars.locatedWindow BetaIrreducible29Expanded.m1006.bad beta1betaModes.m1006.bad row1006_addresses 287 70 = true := by decide +kernel

theorem row1006 : Scalars.Receipt GateBits.models[3]! 1006 beta1betaModes.m1006.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible29Modes.m1006) (expanded := BetaIrreducible29Expanded.m1006.bad)
    (ids := BetaPrefixes.p331) (addresses := row1006_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible29Book.complete1006
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1006_window0 row1006_window1) row1006_window2) row1006_window3); rw [row1006_length]; exact h))

theorem row1009 : Scalars.Receipt GateBits.models[3]! 1009 beta1betaModes.m1009.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible21Modes.m1009) (expanded := BetaIrreducible21Expanded.m1009.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 4 12 0xa871b6529430).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible21Book.complete1009
    (by decide +kernel) (by decide +kernel)

def row1012_addresses : Array Nat := (wordBlock 8 60 0x6564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4847464544434237363534332221201f1e1d1c1b0f0e0d0c0b0908070605040300 ++
      wordBlock 8 60 0x3c3a3b39383231302f2e2d2b2c1a181719160a07060803050402eae9e8e7e6e4e3e2e1e0dfdedb9897969594939291908f8e8d8c8b8a898887686766 ++
      wordBlock 8 60 0xe3dee0dfdcdad9d7d8d6d5d3d4d2d1ced0cfcac9cdcbcc858486838281807f7e7d7c7b7a79787776756e6d6b6a697473726f71706c4a434247464544 ++
      wordBlock 8 60 0xabaaa9a8a7a6a5a4a3a09f9ea29d9c999b9aa14945444342474641403f3e3d26252324292a272815141312111006080704030501f5f1f4f3f2e5e2e1 ++
      wordBlock 8 42 0xf0eeedecefebe1e3e2dfdee0ddc8c7c5c6c4c3c1c2c0bfbcbebdb8b7bbb9bab6b5b4b3b2b1b0afaeacad).toArray

theorem row1012_length : List.length BetaIrreducible27Expanded.m1012.bad = 282 := by decide +kernel

theorem row1012_window0 : Scalars.locatedWindow BetaIrreducible27Expanded.m1012.bad beta1betaModes.m1012.bad row1012_addresses 0 100 = true := by decide +kernel

theorem row1012_window1 : Scalars.locatedWindow BetaIrreducible27Expanded.m1012.bad beta1betaModes.m1012.bad row1012_addresses 100 100 = true := by decide +kernel

theorem row1012_window2 : Scalars.locatedWindow BetaIrreducible27Expanded.m1012.bad beta1betaModes.m1012.bad row1012_addresses 200 82 = true := by decide +kernel

theorem row1012 : Scalars.Receipt GateBits.models[3]! 1012 beta1betaModes.m1012.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible27Modes.m1012) (expanded := BetaIrreducible27Expanded.m1012.bad)
    (ids := BetaPrefixes.p331) (addresses := row1012_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible27Book.complete1012
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1012_window0 row1012_window1) row1012_window2); rw [row1012_length]; exact h))

def row1018_addresses : Array Nat := (wordBlock 8 60 0x8281807f7e7d7c7b7a795b5a595857565554535251504f4e4d4c4b4a494847464544434241403f2d2c2b2a2928272322211d1b180908070605040300 ++
      wordBlock 8 60 0x6b6a69686763627877706f6461605c5f5e5d383e3d3c3a3b39262524201c1a1716151411131201e4e3e2e1e0dfdedb8f8e8d8c8b8a89888786858483 ++
      wordBlock 8 60 0x33323137302f2e1f1e190e100f0d0a0c0b02f2f0f1efeeedecdddad9d5d4d0cfd6d8d7d3d2d1cecdcbcccac8c6c4c9c7c57271767574736e66656c6d ++
      wordBlock 8 60 0xe8e7e6e5dcbebdc3c2bcbbb8bab9c1c0bfb7b6b5b3b4afb2aeb1adb09d9c9b9a9f9eaaa9a8a6a7a5a4a3acab9998a2a19796a0959493929190363534 ++
      wordBlock 8 3 0xe9ebea).toArray

theorem row1018_length : List.length BetaIrreducible23Expanded.m1018.bad = 243 := by decide +kernel

theorem row1018_window0 : Scalars.locatedWindow BetaIrreducible23Expanded.m1018.bad beta1betaModes.m1018.bad row1018_addresses 0 100 = true := by decide +kernel

theorem row1018_window1 : Scalars.locatedWindow BetaIrreducible23Expanded.m1018.bad beta1betaModes.m1018.bad row1018_addresses 100 100 = true := by decide +kernel

theorem row1018_window2 : Scalars.locatedWindow BetaIrreducible23Expanded.m1018.bad beta1betaModes.m1018.bad row1018_addresses 200 43 = true := by decide +kernel

theorem row1018 : Scalars.Receipt GateBits.models[3]! 1018 beta1betaModes.m1018.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible23Modes.m1018) (expanded := BetaIrreducible23Expanded.m1018.bad)
    (ids := BetaPrefixes.p331) (addresses := row1018_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible23Book.complete1018
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1018_window0 row1018_window1) row1018_window2); rw [row1018_length]; exact h))

theorem row1028 : Scalars.Receipt GateBits.models[3]! 1028 beta1betaModes.m1028.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible33Modes.m1028) (expanded := BetaIrreducible33Expanded.m1028.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 5 36 0xf76d79d68a39883fef387ba09398a1e6a516b16839840).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible33Book.complete1028
    (by decide +kernel) (by decide +kernel)

def row1030_addresses : Array Nat := (wordBlock 9 60 0x369b0d66a349a0ce6632990c66230980be5e2e970b65a2c9208e46229108642209007e3e1e8f0763a1c8e06e361a8d06628138984a240f878160a048200e06028100200 ++
      wordBlock 9 60 0x251249e4e2693096361a8d066381b8b4582b150a446220e86c381a0c8602e1601809d6ea74ba1cee66db69b2d86bb59aad469b4992c863b18ee763a9d0e672389c0de6e ++
      wordBlock 9 60 0x80bf200ff7f3f5c8e372b89c2dc7037dbcdd6632d9aca6230d84c062b057ebe5eaf176b656aad54ac54aa14eba5cae16eb55a2cd64b1582b95e552a14cb0572b148a250 ++
      wordBlock 9 60 0x4e26d24914823d188e46a25148845a592a994d2612e9449a090e8642a110681401fcfc7d3e1ecf4793c0d066381b8d86a32188b8602f108802a1409848220f080381a0c ++
      wordBlock 9 30 0x1f6f97c3ddecfa7abd1e6f278bb5d8f077bb9a0cf68b3948a652a8546a25027d3c9d).toArray

theorem row1030_length : List.length BetaIrreducible26Expanded.m1030.bad = 270 := by decide +kernel

theorem row1030_window0 : Scalars.locatedWindow BetaIrreducible26Expanded.m1030.bad beta1betaModes.m1030.bad row1030_addresses 0 100 = true := by decide +kernel

theorem row1030_window1 : Scalars.locatedWindow BetaIrreducible26Expanded.m1030.bad beta1betaModes.m1030.bad row1030_addresses 100 100 = true := by decide +kernel

theorem row1030_window2 : Scalars.locatedWindow BetaIrreducible26Expanded.m1030.bad beta1betaModes.m1030.bad row1030_addresses 200 70 = true := by decide +kernel

theorem row1030 : Scalars.Receipt GateBits.models[3]! 1030 beta1betaModes.m1030.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible26Modes.m1030) (expanded := BetaIrreducible26Expanded.m1030.bad)
    (ids := BetaPrefixes.p331) (addresses := row1030_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible26Book.complete1030
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1030_window0 row1030_window1) row1030_window2); rw [row1030_length]; exact h))

def row1036_addresses : Array Nat := (wordBlock 8 60 0x211d1c1b1a191817161514878382817e5251504f4e4d4c4b4a4948474645444337363534333231302f2e2d2c2b2a27201f1e09080706050403020100 ++
      wordBlock 8 60 0x56585455532a2c2b29252624131110120f0e0b0c0d0a8c8684857f7d7c76757472736f71706e7b797a78774240413f3d3c3e3b383a392b2a2c282322 ++
      wordBlock 8 27 0x8b8a8889806d6c67656463666260615f5e6b6a69685d5b5c575a59).toArray

theorem row1036_length : List.length BetaIrreducible22Expanded.m1036.bad = 147 := by decide +kernel

theorem row1036_window0 : Scalars.locatedWindow BetaIrreducible22Expanded.m1036.bad beta1betaModes.m1036.bad row1036_addresses 0 100 = true := by decide +kernel

theorem row1036_window1 : Scalars.locatedWindow BetaIrreducible22Expanded.m1036.bad beta1betaModes.m1036.bad row1036_addresses 100 47 = true := by decide +kernel

theorem row1036 : Scalars.Receipt GateBits.models[3]! 1036 beta1betaModes.m1036.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible22Modes.m1036) (expanded := BetaIrreducible22Expanded.m1036.bad)
    (ids := BetaPrefixes.p331) (addresses := row1036_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible22Book.complete1036
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1036_window0 row1036_window1); rw [row1036_length]; exact h))

def row1038_addresses : Array Nat := (wordBlock 9 60 0x3c9e0ee763a9d0e672389c0de6e369b0d66a349a0ce6632990c66230980be5e2e9188a442190882401f8f87a3c1b8d8622e168502612088401e0e068301606028100600 ++
      wordBlock 9 60 0x180bc5629138b05428130944823050241007014421f0e86c32170a84c21f6fa7cbe1eef67abd1e6f278bc1d6ea74ba1cee45329548a351285409f4f275389b4d2653097 ++
      wordBlock 9 60 0x72b89c0de71b85bedc6eb6db4d96c35dacd56a2592a934a249229047a390e8d4622d128a4421908854120d027d3e200fe7e3d9e8b45b2e164b0572a950ac53290e47035 ++
      wordBlock 9 60 0x53ab1564e279449a5026128924b2411c743b1a0cc641f11078421d10070361a0c8602e160a8065b2c95caa5d299449a4efe7ec1a090283c160701803fdf8ed763a1cee9 ++
      wordBlock 9 60 0x8e46e2f1a8b4662b188a44a271177bb9cee97439998cf65b3994cd64b218ec662b4da4d16831186c260afd80bd5f2f176ba5cae16cb75aad166b1592bd60aa56ab952a8 ++
      wordBlock 9 9 0x1259248a43239047e3b1e).toArray

theorem row1038_length : List.length BetaIrreducible10Expanded.m1038.bad = 309 := by decide +kernel

theorem row1038_window0 : Scalars.locatedWindow BetaIrreducible10Expanded.m1038.bad beta1betaModes.m1038.bad row1038_addresses 0 100 = true := by decide +kernel

theorem row1038_window1 : Scalars.locatedWindow BetaIrreducible10Expanded.m1038.bad beta1betaModes.m1038.bad row1038_addresses 100 100 = true := by decide +kernel

theorem row1038_window2 : Scalars.locatedWindow BetaIrreducible10Expanded.m1038.bad beta1betaModes.m1038.bad row1038_addresses 200 87 = true := by decide +kernel

theorem row1038_window3 : Scalars.locatedWindow BetaIrreducible10Expanded.m1038.bad beta1betaModes.m1038.bad row1038_addresses 287 22 = true := by decide +kernel

theorem row1038 : Scalars.Receipt GateBits.models[3]! 1038 beta1betaModes.m1038.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible10Modes.m1038) (expanded := BetaIrreducible10Expanded.m1038.bad)
    (ids := BetaPrefixes.p331) (addresses := row1038_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible10Book.complete1038
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1038_window0 row1038_window1) row1038_window2) row1038_window3); rw [row1038_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts4
