module

public import Draft.Core.GateRowsData.BetaIrreducible10Book
public import Draft.Core.GateRowsData.BetaIrreducible10Expanded
public import Draft.Core.GateRowsData.BetaIrreducible19Book
public import Draft.Core.GateRowsData.BetaIrreducible19Expanded
public import Draft.Core.GateRowsData.BetaIrreducible22Book
public import Draft.Core.GateRowsData.BetaIrreducible22Expanded
public import Draft.Core.GateRowsData.BetaIrreducible24Book
public import Draft.Core.GateRowsData.BetaIrreducible24Expanded
public import Draft.Core.GateRowsData.BetaIrreducible26Book
public import Draft.Core.GateRowsData.BetaIrreducible26Expanded
public import Draft.Core.GateRowsData.BetaIrreducible29Book
public import Draft.Core.GateRowsData.BetaIrreducible29Expanded
public import Draft.Core.GateRowsData.BetaIrreducible30Book
public import Draft.Core.GateRowsData.BetaIrreducible30Expanded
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
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts34

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2394 : Scalars.Receipt GateBits.models[3]! 2394 beta1betaModes.m2394.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible5Modes.m2394) (expanded := BetaIrreducible5Expanded.m2394.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 5 36 0xe62f67c60d62d49eeb3383e2e398a4dd6928c1e818820).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible5Book.complete2394
    (by decide +kernel) (by decide +kernel)

theorem row2404 : Scalars.Receipt GateBits.models[3]! 2404 beta1betaModes.m2404.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible19Modes.m2404) (expanded := BetaIrreducible19Expanded.m2404.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 4 15 0xa9872edcb165430).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible19Book.complete2404
    (by decide +kernel) (by decide +kernel)

theorem row2406 : Scalars.Receipt GateBits.models[3]! 2406 beta1betaModes.m2406.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible8Modes.m2406) (expanded := BetaIrreducible8Expanded.m2406.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 7 60 0x76e9cb15ec1bb566e1b3464992224e951a1d7ab4e8cf9a1203e78e9c3668c982e58a9426488901e3868c16284880e182840608080 ++
      wordBlock 7 60 0xd5a75e6d19f260c77f15ec376cdcb16ebdaad3664e952e3498b22247874aad1a9429cfd3af567cda32ad56a572c54a203e7905fbd).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible8Book.complete2406
    (by decide +kernel) (by decide +kernel)

theorem row2412 : Scalars.Receipt GateBits.models[3]! 2412 beta1betaModes.m2412.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible4Modes.m2412) (expanded := BetaIrreducible4Expanded.m2412.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 42 0x89d79a6dc40f44d30b24a8df8175953d140e1c61448596144d24503c80c2040).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible4Book.complete2412
    (by decide +kernel) (by decide +kernel)

theorem row2446 : Scalars.Receipt GateBits.models[3]! 2446 beta1betaModes.m2446.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible30Modes.m2446) (expanded := BetaIrreducible30Expanded.m2446.bad)
    (ids := BetaPrefixes.p331) (addresses := (wordBlock 6 60 0xbadc2baa9b135114903c6207103e37d33db581f8a16996165571c62050689e69648de75c6ce34c2ca2481c6080 ++
      wordBlock 6 3 0x32c6f).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible30Book.complete2446
    (by decide +kernel) (by decide +kernel)

def row2488_addresses : Array Nat := (wordBlock 8 60 0x100605027271706f6e6d6c6b6a69686766656463624e4d4c4b4a494847464544434241403f3e3d3c36323130261e1d1c1b1a19181412090807040300 ++
      wordBlock 8 60 0x16150c0d0e0b0a01a7a6a5a4a3a2a19c9b9a999897a09f9e9d605f615e5d5c5b5a595851504f5754565552533b3534332f2321242522201f1713110f ++
      wordBlock 8 48 0x939295969491908e8d8f8c8b8a898887868583848180827f7d7c7e76747573797b7a78773a3839372e2a2d2b2c292827).toArray

theorem row2488_length : List.length BetaIrreducible26Expanded.m2488.bad = 168 := by decide +kernel

theorem row2488_window0 : Scalars.locatedWindow BetaIrreducible26Expanded.m2488.bad beta1betaModes.m2488.bad row2488_addresses 0 100 = true := by decide +kernel

theorem row2488_window1 : Scalars.locatedWindow BetaIrreducible26Expanded.m2488.bad beta1betaModes.m2488.bad row2488_addresses 100 68 = true := by decide +kernel

theorem row2488 : Scalars.Receipt GateBits.models[3]! 2488 beta1betaModes.m2488.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible26Modes.m2488) (expanded := BetaIrreducible26Expanded.m2488.bad)
    (ids := BetaPrefixes.p331) (addresses := row2488_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible26Book.complete2488
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row2488_window0 row2488_window1); rw [row2488_length]; exact h))

theorem row2494 : Scalars.Receipt GateBits.models[3]! 2494 beta1betaModes.m2494.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible22Modes.m2494) (expanded := BetaIrreducible22Expanded.m2494.bad)
    (ids := BetaPrefixes.p331) (addresses := (wordBlock 6 51 0x2caeaa299e68659228ce2c8083cafc2eb7169961759534a1c41607de75c6d44d24503cc246040).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible22Book.complete2494
    (by decide +kernel) (by decide +kernel)

def row2496_addresses : Array Nat := (wordBlock 8 60 0x15140d0c0e0908040261605f5e5d5c5b5a5958575655545352403f3e3d3c3b3a393837363534333231301e1d1c1b1a19131211100f0e0d0c07060300 ++
      wordBlock 8 60 0x262925282427232221201f0c0e0d0b0a050192918e8d8c8b8887908f8a89868584834f4e4a48464b4947454451504d4c4342412e2c2a2f2d2b181716 ++
      wordBlock 8 33 0x7c7b8281807f7a7978777e7d767574736a696f726e716d7068676c6b6665646362).toArray

theorem row2496_length : List.length BetaIrreducible10Expanded.m2496.bad = 153 := by decide +kernel

theorem row2496_window0 : Scalars.locatedWindow BetaIrreducible10Expanded.m2496.bad beta1betaModes.m2496.bad row2496_addresses 0 100 = true := by decide +kernel

theorem row2496_window1 : Scalars.locatedWindow BetaIrreducible10Expanded.m2496.bad beta1betaModes.m2496.bad row2496_addresses 100 53 = true := by decide +kernel

theorem row2496 : Scalars.Receipt GateBits.models[3]! 2496 beta1betaModes.m2496.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible10Modes.m2496) (expanded := BetaIrreducible10Expanded.m2496.bad)
    (ids := BetaPrefixes.p331) (addresses := row2496_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible10Book.complete2496
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row2496_window0 row2496_window1); rw [row2496_length]; exact h))

theorem row2515 : Scalars.Receipt GateBits.models[3]! 2515 beta1betaModes.m2515.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible24Modes.m2515) (expanded := BetaIrreducible24Expanded.m2515.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 60 0x75c7de5d65542ca248b6cbee75c7de6586da8e28604d24501c61449e69648e28607de75c6da6583ce34c0c2040 ++
      wordBlock 6 12 0xa68aea6da6588608e2).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible24Book.complete2515
    (by decide +kernel) (by decide +kernel)

def row2518_addresses : Array Nat := (wordBlock 9 60 0x52a88ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a44218d06632188c05e2e168b0562a148a04e221085c2c10078381a0c038180a04018080200 ++
      wordBlock 9 60 0x280c05158a44e25118843e1d0d8642e15098441e0d0574ba1cee672b91c6e270b81bede6eb71b6da6cb61aed66ab51a6d268b419ec96431966b258ac15eae56aa14ea6 ++
      wordBlock 9 60 0x552b156a9522851e905027d3c9d4e26936994c25d2c954a249269145a311489472351087209087c3d1f900763a1e0d872381b8d446241007c2415098502208048000204 ++
      wordBlock 9 60 0x100c020002016a14ba8d3e9d4da652a9348a251a8b47a1d0aa50280bfdfd0481c01f2fa7dbe1e0f57a3c9e6f17ebf1ecf776bb1d6ef773a99ace63b0182c561b0988bf ++
      wordBlock 9 60 0x5d2ed70b45bad96aa3431f4f8854220d04813b1ecea7a3c9dcf0743fa00fc72399c0e26d361bcdc69351acd06633994c66430980be622f0944c1e0e868321b0e060140b ++
      wordBlock 9 51 0x4de75399b4d669339c506813f9ecf27d3298cee5d2d964ae612f9546e39198d49651299349e49239145e31208fc863d1d8b33196ca5f2f578b9).toArray

theorem row2518_length : List.length BetaIrreducible29Expanded.m2518.bad = 351 := by decide +kernel

theorem row2518_window0 : Scalars.locatedWindow BetaIrreducible29Expanded.m2518.bad beta1betaModes.m2518.bad row2518_addresses 0 100 = true := by decide +kernel

theorem row2518_window1 : Scalars.locatedWindow BetaIrreducible29Expanded.m2518.bad beta1betaModes.m2518.bad row2518_addresses 100 100 = true := by decide +kernel

theorem row2518_window2 : Scalars.locatedWindow BetaIrreducible29Expanded.m2518.bad beta1betaModes.m2518.bad row2518_addresses 200 87 = true := by decide +kernel

theorem row2518_window3 : Scalars.locatedWindow BetaIrreducible29Expanded.m2518.bad beta1betaModes.m2518.bad row2518_addresses 287 64 = true := by decide +kernel

theorem row2518 : Scalars.Receipt GateBits.models[3]! 2518 beta1betaModes.m2518.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible29Modes.m2518) (expanded := BetaIrreducible29Expanded.m2518.bad)
    (ids := BetaPrefixes.p331) (addresses := row2518_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible29Book.complete2518
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row2518_window0 row2518_window1) row2518_window2) row2518_window3); rw [row2518_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts34
