module

public import Draft.Core.GateRowsData.ScalarOrbit3x1794Join
public import Draft.Core.GateRowsData.BetaIrreducible4Book
public import Draft.Core.GateRowsData.BetaIrreducible4Expanded
public import Draft.Core.GateRowsData.BetaIrreducible9Book
public import Draft.Core.GateRowsData.BetaIrreducible9Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts28

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1794 : Scalars.Receipt GateBits.models[3]! 1794 beta1betaModes.m1794.bad :=
  ScalarOrbit3x1794.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible9Book.complete1794

def row1800_addresses : Array Nat := (wordBlock 9 60 0x2b958aa5429948a250198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200 ++
      wordBlock 9 60 0x7ebf1f6fa7cbe1eef67abd1e6f278bc1deee76bb1d6ea74ba1cee672b91c6e270b0d84c1602fd7cbd5e2ed74b95c2c962b057ab8ca6431988c2602f978ba5c2d968b258 ++
      wordBlock 9 60 0xddeeb73b8dbedb6bb4d9ecb63b0a250e8541a04fe7d3d9e4ee75399c4de6d359a4ce6531984be5d2d964ae55299449e4d259248e45219047e3d1d8e46e070280c01fefe ++
      wordBlock 9 60 0x2410c8244210fc7c3d1d8e8784f269388c45200d06c351b8e4700f04038140d0602c12060100008030081c0a100b85824110a85027cfe773799cbe570b83c0dfefb7bbc ++
      wordBlock 9 60 0x84c220b0475b9dc6e1713b1d4e874b99cae46db69b2d76c355ace06fb79badc5bad96ab459aa550ab5528d44a050a75389b56ab14ea5532913e9e4c269324726128924b ++
      wordBlock 9 60 0xd6eb3419fc662f138ad7e9b55a9d46af4fa5d1e9343a2cee73339acbe5b3d9bcc6532792cae471d90c7e371187c34621d0f86c32210a85c6a33158bc5a291388c4a0f06 ++
      wordBlock 9 60 0x3e1b4d87a351a4d667331a00c050100400040181c2e1509848221408058120f04030160e05037c5dff0f83bddde4f238dc5e271f87b3d96c761b8dd6ef73b5db6d36fae ++
      wordBlock 9 60 0x753a1d2c965b3594cc69b519cd268b419ec863b198ac447a391a8c4b25d2a944522d12934921d108642a45208341210f2783b9d8ea74401fd027e381c8e66e379c4f67d ++
      wordBlock 9 60 0xb2d92c762b0d82bf7ebee07057bbe602f57fbbddaf378badcee574b8d7ab95dabd52ab53a955aa151add6a9f4ea6d329759ac52a9149a3d168ce776399c8e575b8dc4e1 ++
      wordBlock 9 39 0x773b3d8ed75fb7d1e875babd4e9f4b6bb6da6df61b2d9ec777badcee2e16fb7617096db65aad783b4da2cf66).toArray

theorem row1800_length : List.length BetaIrreducible4Expanded.m1800.bad = 579 := by decide +kernel

theorem row1800_window0 : Scalars.locatedWindow BetaIrreducible4Expanded.m1800.bad beta1betaModes.m1800.bad row1800_addresses 0 100 = true := by decide +kernel

theorem row1800_window1 : Scalars.locatedWindow BetaIrreducible4Expanded.m1800.bad beta1betaModes.m1800.bad row1800_addresses 100 100 = true := by decide +kernel

theorem row1800_window2 : Scalars.locatedWindow BetaIrreducible4Expanded.m1800.bad beta1betaModes.m1800.bad row1800_addresses 200 87 = true := by decide +kernel

theorem row1800_window3 : Scalars.locatedWindow BetaIrreducible4Expanded.m1800.bad beta1betaModes.m1800.bad row1800_addresses 287 70 = true := by decide +kernel

theorem row1800_window4 : Scalars.locatedWindow BetaIrreducible4Expanded.m1800.bad beta1betaModes.m1800.bad row1800_addresses 357 59 = true := by decide +kernel

theorem row1800_window5 : Scalars.locatedWindow BetaIrreducible4Expanded.m1800.bad beta1betaModes.m1800.bad row1800_addresses 416 53 = true := by decide +kernel

theorem row1800_window6 : Scalars.locatedWindow BetaIrreducible4Expanded.m1800.bad beta1betaModes.m1800.bad row1800_addresses 469 48 = true := by decide +kernel

theorem row1800_window7 : Scalars.locatedWindow BetaIrreducible4Expanded.m1800.bad beta1betaModes.m1800.bad row1800_addresses 517 44 = true := by decide +kernel

theorem row1800_window8 : Scalars.locatedWindow BetaIrreducible4Expanded.m1800.bad beta1betaModes.m1800.bad row1800_addresses 561 18 = true := by decide +kernel

theorem row1800 : Scalars.Receipt GateBits.models[3]! 1800 beta1betaModes.m1800.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible4Modes.m1800) (expanded := BetaIrreducible4Expanded.m1800.bad)
    (ids := BetaPrefixes.p33) (addresses := row1800_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible4Book.complete1800
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1800_window0 row1800_window1) row1800_window2) row1800_window3) row1800_window4) row1800_window5) row1800_window6) row1800_window7) row1800_window8); rw [row1800_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts28
