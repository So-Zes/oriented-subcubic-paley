module

public import Draft.Core.GateRowsData.BetaIrreducible10Book
public import Draft.Core.GateRowsData.BetaIrreducible10Expanded
public import Draft.Core.GateRowsData.BetaIrreducible19Book
public import Draft.Core.GateRowsData.BetaIrreducible19Expanded
public import Draft.Core.GateRowsData.BetaIrreducible26Book
public import Draft.Core.GateRowsData.BetaIrreducible26Expanded
public import Draft.Core.GateRowsData.BetaIrreducible28Book
public import Draft.Core.GateRowsData.BetaIrreducible28Expanded
public import Draft.Core.GateRowsData.BetaIrreducible30Book
public import Draft.Core.GateRowsData.BetaIrreducible30Expanded
public import Draft.Core.GateRowsData.BetaIrreducible35Book
public import Draft.Core.GateRowsData.BetaIrreducible35Expanded
public import Draft.Core.GateRowsData.BetaIrreducible37Book
public import Draft.Core.GateRowsData.BetaIrreducible37Expanded
public import Draft.Core.GateRowsData.BetaIrreducible4Book
public import Draft.Core.GateRowsData.BetaIrreducible4Expanded
public import Draft.Core.GateRowsData.BetaIrreducible5Book
public import Draft.Core.GateRowsData.BetaIrreducible5Expanded
public import Draft.Core.GateRowsData.BetaIrreducible8Book
public import Draft.Core.GateRowsData.BetaIrreducible8Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts3

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row930_addresses : Array Nat := (wordBlock 7 60 0x44914aa509d2a6428070d163000203bb6ead3a33e6c172ddaaeddb3568cd9313e78e9c3668c982e58a9426488901e182840608080 ++
      wordBlock 7 60 0xc786cce9b327cb95263488f1624385020be7eedd3872f5e091420381000ba73d9af3e6d196f5fbb62b54a756951a0bd82e5ab15a3 ++
      wordBlock 7 9 0x72e3c37e6d19f262).toArray

theorem row930_length : List.length BetaIrreducible10Expanded.m930.bad = 129 := by decide +kernel

theorem row930_window0 : Scalars.locatedWindow BetaIrreducible10Expanded.m930.bad beta1betaModes.m930.bad row930_addresses 0 100 = true := by decide +kernel

theorem row930_window1 : Scalars.locatedWindow BetaIrreducible10Expanded.m930.bad beta1betaModes.m930.bad row930_addresses 100 29 = true := by decide +kernel

theorem row930 : Scalars.Receipt GateBits.models[3]! 930 beta1betaModes.m930.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible10Modes.m930) (expanded := BetaIrreducible10Expanded.m930.bad)
    (ids := BetaPrefixes.p331) (addresses := row930_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible10Book.complete930
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row930_window0 row930_window1); rw [row930_length]; exact h))

def row936_addresses : Array Nat := (wordBlock 8 60 0xf101d1917151a1816148584838281807f7e3837363534333231302f2e2d2c2b2a292827262524232221201f1e0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x494a4d4e4843424645474041443c3f3b3e3a3d39888982807e83817f7a79787775737271706f6d76746e6c7d7c7b6a67646b69686665631c1b121113 ++
      wordBlock 8 30 0x878680837f827e81535152545b6261605f5e5a5d595c585557564c504b4f).toArray

theorem row936_length : List.length BetaIrreducible5Expanded.m936.bad = 150 := by decide +kernel

theorem row936_window0 : Scalars.locatedWindow BetaIrreducible5Expanded.m936.bad beta1betaModes.m936.bad row936_addresses 0 100 = true := by decide +kernel

theorem row936_window1 : Scalars.locatedWindow BetaIrreducible5Expanded.m936.bad beta1betaModes.m936.bad row936_addresses 100 50 = true := by decide +kernel

theorem row936 : Scalars.Receipt GateBits.models[3]! 936 beta1betaModes.m936.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible5Modes.m936) (expanded := BetaIrreducible5Expanded.m936.bad)
    (ids := BetaPrefixes.p33) (addresses := row936_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible5Book.complete936
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row936_window0 row936_window1); rw [row936_length]; exact h))

theorem row946 : Scalars.Receipt GateBits.models[3]! 946 beta1betaModes.m946.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible19Modes.m946) (expanded := BetaIrreducible19Expanded.m946.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 3 6 0x23a50).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible19Book.complete946
    (by decide +kernel) (by decide +kernel)

theorem row948 : Scalars.Receipt GateBits.models[3]! 948 beta1betaModes.m948.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible8Modes.m948) (expanded := BetaIrreducible8Expanded.m948.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 5 30 0x37acce5183dcdef2d45a92839b17ab0a418820).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible8Book.complete948
    (by decide +kernel) (by decide +kernel)

def row954_addresses : Array Nat := (wordBlock 8 60 0x1f1e1c25241b0100028a838281807f7e434241403f3e3d3c3b3a393837363534331a191817161514131211100f0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x50534f574e4d4b4c484745464a49440002018b8987887f7e807b79777c7a78767d7472707573716f6d6e2e3032312f2c2a282d2b292726212322201d ++
      wordBlock 8 33 0x8c8685847e807f696c686b676a6665616460635f625e5c5d565b5a585952555154).toArray

theorem row954_length : List.length BetaIrreducible4Expanded.m954.bad = 153 := by decide +kernel

theorem row954_window0 : Scalars.locatedWindow BetaIrreducible4Expanded.m954.bad beta1betaModes.m954.bad row954_addresses 0 100 = true := by decide +kernel

theorem row954_window1 : Scalars.locatedWindow BetaIrreducible4Expanded.m954.bad beta1betaModes.m954.bad row954_addresses 100 53 = true := by decide +kernel

theorem row954 : Scalars.Receipt GateBits.models[3]! 954 beta1betaModes.m954.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible4Modes.m954) (expanded := BetaIrreducible4Expanded.m954.bad)
    (ids := BetaPrefixes.p33) (addresses := row954_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible4Book.complete954
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row954_window0 row954_window1); rw [row954_length]; exact h))

theorem row980 : Scalars.Receipt GateBits.models[3]! 980 beta1betaModes.m980.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible37Modes.m980) (expanded := BetaIrreducible37Expanded.m980.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 5 18 0x18e6a56a83e2520d0730820).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible37Book.complete980
    (by decide +kernel) (by decide +kernel)

theorem row985 : Scalars.Receipt GateBits.models[3]! 985 beta1betaModes.m985.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible26Modes.m985) (expanded := BetaIrreducible26Expanded.m985.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 4 27 0xda9b74102e9ba85021cba963210).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible26Book.complete985
    (by decide +kernel) (by decide +kernel)

theorem row988 : Scalars.Receipt GateBits.models[3]! 988 beta1betaModes.m988.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible30Modes.m988) (expanded := BetaIrreducible30Expanded.m988.bad)
    (ids := BetaPrefixes.p331) (addresses := (wordBlock 6 60 0xb2aae69258e9a2724b287185ef9eb2c317de75671b6976582892c80c2d74ce28605544d24503ce34c2ca244040 ++
      wordBlock 6 6 0xe37dafb6e).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible30Book.complete988
    (by decide +kernel) (by decide +kernel)

theorem row992 : Scalars.Receipt GateBits.models[3]! 992 beta1betaModes.m992.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible35Modes.m992) (expanded := BetaIrreducible35Expanded.m992.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 7 60 0x5088f9e4084e880a0400282e5d3b68d59af62c16b25cb09111e40707080010178e1bb6386cd19305cb15284c68c16284860608080 ++
      wordBlock 7 12 0x80f5f3f4c9d2a956a9223).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible35Book.complete992
    (by decide +kernel) (by decide +kernel)

def row994_addresses : Array Nat := (wordBlock 9 60 0x31988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a4421908783b1c8e06e361a8d06628138984a240c8602e160a8281208038180200 ++
      wordBlock 9 60 0x11884401f0a04c241108014091c8dc6a33188bc421f0e86c32170a84c220f0682aa14ea652a9146a250a813e9e4ea71369a4ca612e964aa51269248a411e8e33998ca64 ++
      wordBlock 9 60 0x78bbddced763a9d68d4622d148844a1d0c854220d0481401f0fe7e3e9ecf4793c1a8d2683b9d8ea74391cce270369acde6e36100823a198d070371a8d85a2c150a45622 ++
      wordBlock 9 60 0x1a8cc68371c0c86230178b8361e0e870340f07034180b0180a5d2c95cb655298b4562913894460d058542611078240e03027f3f5f0f77b3d5e9007fbf1f6fa7cbcde4f0 ++
      wordBlock 9 60 0x6e36db4d973b99cae46c35dacd56a34da4d16833d8cc56230d82c266b3998cb64b2990c7602f97abc5fae574bb59ac962b056abd5cac552ad52b85b2d568b71f8f87a36 ++
      wordBlock 9 27 0x4a2492392c9e4d21914823d1f8ec220f0682c2a12e271b81c2e974379badf).toArray

theorem row994_length : List.length BetaIrreducible28Expanded.m994.bad = 327 := by decide +kernel

theorem row994_window0 : Scalars.locatedWindow BetaIrreducible28Expanded.m994.bad beta1betaModes.m994.bad row994_addresses 0 100 = true := by decide +kernel

theorem row994_window1 : Scalars.locatedWindow BetaIrreducible28Expanded.m994.bad beta1betaModes.m994.bad row994_addresses 100 100 = true := by decide +kernel

theorem row994_window2 : Scalars.locatedWindow BetaIrreducible28Expanded.m994.bad beta1betaModes.m994.bad row994_addresses 200 87 = true := by decide +kernel

theorem row994_window3 : Scalars.locatedWindow BetaIrreducible28Expanded.m994.bad beta1betaModes.m994.bad row994_addresses 287 40 = true := by decide +kernel

theorem row994 : Scalars.Receipt GateBits.models[3]! 994 beta1betaModes.m994.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible28Modes.m994) (expanded := BetaIrreducible28Expanded.m994.bad)
    (ids := BetaPrefixes.p331) (addresses := row994_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible28Book.complete994
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row994_window0 row994_window1) row994_window2) row994_window3); rw [row994_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts3
