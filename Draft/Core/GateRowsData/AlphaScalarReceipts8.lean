module

public import Draft.Core.GateRowsData.AlphaIrreducible8Book
public import Draft.Core.GateRowsData.AlphaIrreducible8Expanded
public import Draft.Core.GateRowsData.AlphaScalarPrefixes
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the alpha model -/

namespace Seven.GateSheet.AlphaScalarReceipts8

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row850 : Scalars.Receipt GateBits.models[1]! 850 alpha1betaModes.m850.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible8Modes.m850) (expanded := AlphaIrreducible8Expanded.m850.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 4 12 0x9867ba325410).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible8Book.complete850
    (by decide +kernel) (by decide +kernel)

def row851_addresses : Array Nat := (wordBlock 8 60 0x2625243c3d35343331302f2d2e232204054a494847464544434241403f3e21201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a090807060100 ++
      wordBlock 8 60 0x6c6b73725e5d5c5b5a596658565755545351525064654f4e4d616362605f4c4b0203807f7e7a787976777d7c7b75743b3a39383736322c2a2b292827 ++
      wordBlock 8 9 0x71706f6e696a68676d).toArray

theorem row851_length : List.length AlphaIrreducible8Expanded.m851.bad = 129 := by decide +kernel

theorem row851_window0 : Scalars.locatedWindow AlphaIrreducible8Expanded.m851.bad alpha1betaModes.m851.bad row851_addresses 0 100 = true := by decide +kernel

theorem row851_window1 : Scalars.locatedWindow AlphaIrreducible8Expanded.m851.bad alpha1betaModes.m851.bad row851_addresses 100 29 = true := by decide +kernel

theorem row851 : Scalars.Receipt GateBits.models[1]! 851 alpha1betaModes.m851.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible8Modes.m851) (expanded := AlphaIrreducible8Expanded.m851.bad)
    (ids := AlphaPrefixes.p32) (addresses := row851_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible8Book.complete851
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row851_window0 row851_window1); rw [row851_length]; exact h))

def row853_addresses : Array Nat := (wordBlock 7 60 0x96cdab464c52a33e74e1b3464b980e102d7ad56a53a54684f9d366407ef9ebc76e9cb86ed9529509d324407878e1a3058a1218080 ++
      wordBlock 7 60 0xd5a7467d99b2e4c77305bbd7ed5db38ac6160bd62e5aad1212c54a122644808040fd76efd39f9f1d7971e1be44689265478b0e141 ++
      wordBlock 7 3 0x1af6ee).toArray

theorem row853_length : List.length AlphaIrreducible8Expanded.m853.bad = 123 := by decide +kernel

theorem row853_window0 : Scalars.locatedWindow AlphaIrreducible8Expanded.m853.bad alpha1betaModes.m853.bad row853_addresses 0 100 = true := by decide +kernel

theorem row853_window1 : Scalars.locatedWindow AlphaIrreducible8Expanded.m853.bad alpha1betaModes.m853.bad row853_addresses 100 23 = true := by decide +kernel

theorem row853 : Scalars.Receipt GateBits.models[1]! 853 alpha1betaModes.m853.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible8Modes.m853) (expanded := AlphaIrreducible8Expanded.m853.bad)
    (ids := AlphaPrefixes.p312) (addresses := row853_addresses)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p312 AlphaIrreducible8Book.complete853
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row853_window0 row853_window1); rw [row853_length]; exact h))

theorem row857 : Scalars.Receipt GateBits.models[1]! 857 alpha1betaModes.m857.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible8Modes.m857) (expanded := AlphaIrreducible8Expanded.m857.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 7 60 0x66c95ac203c7070c04002770603f7cf5e203e6ce214688e9e222c608080010154a54274c9521a3260b962a509921a284850608080 ++
      wordBlock 7 12 0x6ae9cb86ed1b305eb96b1).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible8Book.complete857
    (by decide +kernel) (by decide +kernel)

theorem row859 : Scalars.Receipt GateBits.models[1]! 859 alpha1betaModes.m859.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible8Modes.m859) (expanded := AlphaIrreducible8Expanded.m859.bad)
    (ids := AlphaPrefixes.p311) (addresses := (wordBlock 6 48 0xba696ab69b28ae7923289202be165f75b81e71a6172c61418965544d24503ce34c1c40c0).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p311 AlphaIrreducible8Book.complete859
    (by decide +kernel) (by decide +kernel)

theorem row861 : Scalars.Receipt GateBits.models[1]! 861 alpha1betaModes.m861.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible8Modes.m861) (expanded := AlphaIrreducible8Expanded.m861.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 2 3 0x18).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible8Book.complete861
    (by decide +kernel) (by decide +kernel)

theorem row869 : Scalars.Receipt GateBits.models[1]! 869 alpha1betaModes.m869.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible8Modes.m869) (expanded := AlphaIrreducible8Expanded.m869.bad)
    (ids := AlphaPrefixes.p32) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible8Book.complete869
    (by decide +kernel) (by decide +kernel)

theorem row871 : Scalars.Receipt GateBits.models[1]! 871 alpha1betaModes.m871.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible8Modes.m871) (expanded := AlphaIrreducible8Expanded.m871.bad)
    (ids := AlphaPrefixes.p31) (addresses := (wordBlock 2 3 0x18).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p31 AlphaIrreducible8Book.complete871
    (by decide +kernel) (by decide +kernel)

theorem row875 : Scalars.Receipt GateBits.models[1]! 875 alpha1betaModes.m875.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible8Modes.m875) (expanded := AlphaIrreducible8Expanded.m875.bad)
    (ids := AlphaPrefixes.p32) (addresses := (wordBlock 3 6 0x2c688).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p32 AlphaIrreducible8Book.complete875
    (by decide +kernel) (by decide +kernel)

theorem row877 : Scalars.Receipt GateBits.models[1]! 877 alpha1betaModes.m877.bad :=
  Scalars.receipt (m := GateBits.models[1]!) (r := AlphaIrreducible8Modes.m877) (expanded := AlphaIrreducible8Expanded.m877.bad)
    (ids := AlphaPrefixes.p311) (addresses := (wordBlock 7 60 0xb31e3488af1ec382fe24280f9dac50951234280f1f3a7058914224ba72e1bb66ad19b262c17ae5aa53a426488901e3868c0608080 ++
      wordBlock 7 30 0x2c4f9d426cc9752bd3ad4aad194ad5263664d182c5ca150c14384).toArray)
    (by decide +kernel) (by decide +kernel) AlphaScalarPrefixes.p311 AlphaIrreducible8Book.complete877
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.AlphaScalarReceipts8
