module

public import Draft.Core.GateRowsData.BetaIrreducible10Book
public import Draft.Core.GateRowsData.BetaIrreducible10Expanded
public import Draft.Core.GateRowsData.BetaIrreducible14Book
public import Draft.Core.GateRowsData.BetaIrreducible14Expanded
public import Draft.Core.GateRowsData.BetaIrreducible19Book
public import Draft.Core.GateRowsData.BetaIrreducible19Expanded
public import Draft.Core.GateRowsData.BetaIrreducible21Book
public import Draft.Core.GateRowsData.BetaIrreducible21Expanded
public import Draft.Core.GateRowsData.BetaIrreducible24Book
public import Draft.Core.GateRowsData.BetaIrreducible24Expanded
public import Draft.Core.GateRowsData.BetaIrreducible4Book
public import Draft.Core.GateRowsData.BetaIrreducible4Expanded
public import Draft.Core.GateRowsData.BetaIrreducible5Book
public import Draft.Core.GateRowsData.BetaIrreducible5Expanded
public import Draft.Core.GateRowsData.BetaIrreducible8Book
public import Draft.Core.GateRowsData.BetaIrreducible8Expanded
public import Draft.Core.GateRowsData.BetaIrreducible9Book
public import Draft.Core.GateRowsData.BetaIrreducible9Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts26

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1572 : Scalars.Receipt GateBits.models[3]! 1572 beta1betaModes.m1572.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible14Modes.m1572) (expanded := BetaIrreducible14Expanded.m1572.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 2 3 0x18).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible14Book.complete1572
    (by decide +kernel) (by decide +kernel)

def row1576_addresses : Array Nat := (wordBlock 8 60 0x8f8e8d8c8b8a8988878685847d7c7b7a79786f6e6d6c693d3c3b3a393837363534333231302f21201f1e1d1c1b1a19181716150a0908070603020100 ++
      wordBlock 8 60 0xb3b2b0aeafadaaa9a8828083817f7e777675746b68645d5c6766656261635f5e605b5a2d2b2a2e2c2928272625242322141312111005010002929190 ++
      wordBlock 8 60 0xa5a4a39b9a99979698959394727371706a525951504f4e4d5857565355544c4b4948474a464443453e4241403f0e0f0d0c0b04000201b6b5b1acabb4 ++
      wordBlock 8 9 0xa2a1a7a09f9e9d9ca6).toArray

theorem row1576_length : List.length BetaIrreducible21Expanded.m1576.bad = 189 := by decide +kernel

theorem row1576_window0 : Scalars.locatedWindow BetaIrreducible21Expanded.m1576.bad beta1betaModes.m1576.bad row1576_addresses 0 100 = true := by decide +kernel

theorem row1576_window1 : Scalars.locatedWindow BetaIrreducible21Expanded.m1576.bad beta1betaModes.m1576.bad row1576_addresses 100 89 = true := by decide +kernel

theorem row1576 : Scalars.Receipt GateBits.models[3]! 1576 beta1betaModes.m1576.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible21Modes.m1576) (expanded := BetaIrreducible21Expanded.m1576.bad)
    (ids := BetaPrefixes.p331) (addresses := row1576_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible21Book.complete1576
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1576_window0 row1576_window1); rw [row1576_length]; exact h))

def row1578_addresses : Array Nat := (wordBlock 8 60 0x9695949392918b8a89888784807e4241403f3e3d3c3b3a393837363534333231302f2e2d1d1c1b1a191817161514131211100f0a0706050403020100 ++
      wordBlock 8 60 0xa9a5a7a6a48e8d908f8c86837f7c7d7a7b797877747376756d6c7172706f6e6b6a69682c2b282726252a2924212223201f1e0e090804030501000297 ++
      wordBlock 8 60 0xa09f9e9d9c9b9a98998582816562636461605f5e5d66675c5b5a5958565557545352504f4e4d4c4b4a51494846474544430d0c0b030504000201aaa8 ++
      wordBlock 8 3 0xa1a3a2).toArray

theorem row1578_length : List.length BetaIrreducible10Expanded.m1578.bad = 183 := by decide +kernel

theorem row1578_window0 : Scalars.locatedWindow BetaIrreducible10Expanded.m1578.bad beta1betaModes.m1578.bad row1578_addresses 0 100 = true := by decide +kernel

theorem row1578_window1 : Scalars.locatedWindow BetaIrreducible10Expanded.m1578.bad beta1betaModes.m1578.bad row1578_addresses 100 83 = true := by decide +kernel

theorem row1578 : Scalars.Receipt GateBits.models[3]! 1578 beta1betaModes.m1578.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible10Modes.m1578) (expanded := BetaIrreducible10Expanded.m1578.bad)
    (ids := BetaPrefixes.p331) (addresses := row1578_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible10Book.complete1578
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1578_window0 row1578_window1); rw [row1578_length]; exact h))

def row1584_addresses : Array Nat := (wordBlock 7 60 0x142c409040c0800a108901e3860d8b121c282f1dba72e1bb66ad19a344850182e58a9426488901e3868c16284880e182840608080 ++
      wordBlock 7 60 0x70d5b2d58b95a84e99525529028406080011c3c60d2240386142c488a74a8cfa0f9fbd80d5b3368e1bb262bd81c3c74d193e6c386 ++
      wordBlock 7 12 0x9b325ce951e34990d19b7).toArray

theorem row1584_length : List.length BetaIrreducible5Expanded.m1584.bad = 132 := by decide +kernel

theorem row1584_window0 : Scalars.locatedWindow BetaIrreducible5Expanded.m1584.bad beta1betaModes.m1584.bad row1584_addresses 0 100 = true := by decide +kernel

theorem row1584_window1 : Scalars.locatedWindow BetaIrreducible5Expanded.m1584.bad beta1betaModes.m1584.bad row1584_addresses 100 32 = true := by decide +kernel

theorem row1584 : Scalars.Receipt GateBits.models[3]! 1584 beta1betaModes.m1584.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible5Modes.m1584) (expanded := BetaIrreducible5Expanded.m1584.bad)
    (ids := BetaPrefixes.p33) (addresses := row1584_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible5Book.complete1584
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1584_window0 row1584_window1); rw [row1584_length]; exact h))

theorem row1594 : Scalars.Receipt GateBits.models[3]! 1594 beta1betaModes.m1594.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible19Modes.m1594) (expanded := BetaIrreducible19Expanded.m1594.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 5 48 0xef3738c1e10090730ca4d67147358520c2011907bdab25a928398a418820).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible19Book.complete1594
    (by decide +kernel) (by decide +kernel)

theorem row1596 : Scalars.Receipt GateBits.models[3]! 1596 beta1betaModes.m1596.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible8Modes.m1596) (expanded := BetaIrreducible8Expanded.m1596.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 4 9 0x754832610).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible8Book.complete1596
    (by decide +kernel) (by decide +kernel)

theorem row1602 : Scalars.Receipt GateBits.models[3]! 1602 beta1betaModes.m1602.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible4Modes.m1602) (expanded := BetaIrreducible4Expanded.m1602.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 54 0x8dd79c6da6585c51030420072068a07d44d24503c108020718414385654e34c2ca2481c61440c2040).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible4Book.complete1602
    (by decide +kernel) (by decide +kernel)

theorem row1624 : Scalars.Receipt GateBits.models[3]! 1624 beta1betaModes.m1624.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible24Modes.m1624) (expanded := BetaIrreducible24Expanded.m1624.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 7 60 0x7ef8e9c3c6cd192e60589141c286063868c1010080051e2a84e992a446890a03e58a9426488901e3868c16284880e182840608080 ++
      wordBlock 7 45 0x4990ddb3a70e593562d19af5cc16ac56a55070c1470c1a10589140c4000406546890e14082f5e3b).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible24Book.complete1624
    (by decide +kernel) (by decide +kernel)

theorem row1630 : Scalars.Receipt GateBits.models[3]! 1630 beta1betaModes.m1630.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible21Modes.m1630) (expanded := BetaIrreducible21Expanded.m1630.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 60 0x6585d55160401440c2efae78ba9aa69648a38607ca24b0c2040144cb1c2fb689d349140f38d3081c61440c2040 ++
      wordBlock 6 12 0xdf6d74cebb1a75e71b).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible21Book.complete1630
    (by decide +kernel) (by decide +kernel)

theorem row1632 : Scalars.Receipt GateBits.models[3]! 1632 beta1betaModes.m1632.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible9Modes.m1632) (expanded := BetaIrreducible9Expanded.m1632.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 7 60 0x7b0a0bc3a78d1c3664c16285ca870c202020014181972a4c88f1a2a74c95223448501f26488901e3868c16284880e182840608080 ++
      wordBlock 7 48 0xad66ad8a95e9ba76d9cb568ddc3364c57ae60b552c52a1586101c1050210003a33e6d2a13a6438901fbe).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible9Book.complete1632
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.BetaScalarReceipts26
