module

public import Draft.Core.GateRowsData.ScalarOrbit3x1072Join
public import Draft.Core.GateRowsData.BetaIrreducible15Book
public import Draft.Core.GateRowsData.BetaIrreducible15Expanded
public import Draft.Core.GateRowsData.BetaIrreducible23Book
public import Draft.Core.GateRowsData.BetaIrreducible23Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts7

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1068_addresses : Array Nat := (wordBlock 10 60 0x1445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220840b0280902007018050100300800 ++
      wordBlock 10 60 0x55d565555454d52545505294951d3c4ed3a4e5382b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083 ++
      wordBlock 10 60 0x7cdf27c5f07bdee7b5ec7adea7a5e879de6795e478de2785e0741cf739cd731cb71dc67158861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745856057d5e5755c56d5a56558 ++
      wordBlock 10 60 0x96a599625795a559525394a519424f93a4d9324b92a499224791a459124390a419023f8fa3d8f23b8ea398e2378da0a8260881e068160480e02806007fdfe7f5fc7edfa7e5f87ddf67d5f4 ++
      wordBlock 10 60 0x16056154591685714c6719466190631885e150520782007c1d06c1c06819060170070fc3b0dc330bc2b09c22f4bcef2bc6f0bbeeebb6ecbaeeaba6e8b9ee6b96e4b8ee2b66d8b5ed4b4ed0 ++
      wordBlock 10 60 0x45d374d9354a92949d284991d471194611f4791b46912445104350c44d154510f4387d1f0781d07e1fc7b1e47a1dc751d8731c8701c46f1ac6c1a8691a082204801b46e1845f1805c16c5d ++
      wordBlock 10 60 0x6f1ba6ddb8709c470dc06fdbd6f9b96d9b56c5b06c9715c1725bd6d5b9685cd6b5b16a5a56758d66595645894f539485194451543509344cd324bd304b92d4c52b4b12448d204952248516 ++
      wordBlock 10 60 0xabeaeacaab8ca318ae308be2d8ba2c88e22882248861885e148561286a1985a13846358ce348aa278a62889a2587e1d8721e86e108360c82e0e83ddd76ddf779dc769c9729c86d1b3705bb ++
      wordBlock 10 60 0xcbb2bbdaf7bd704c0b00c06fcc1f05c1b03bf6ffbfafbbeaf9be2e0b7ee1b5ad5b46cdb2ecab26c7b3accb22c6ab6acb3ec2af6bcaeac5b12c3afec1b02beaeeb9ae2b7ad6b4adab3ac6b0 ++
      wordBlock 10 60 0x338cd330d434cd232cca37cde374c8324c7318c536cda370d8364b42c8b3308c3310be304bd300bf2f0b12ecb82e4b72d8ba2c0b52bc12058150441003c130500e0340ccbf2cccb31cc32d ++
      wordBlock 10 60 0x635895354c52d3d501414fd3e3e0f73e8f63d4f33d0f93c4f242d0a41909421073bcf04150440cee3b4eb3b0ea409013f4fc400fb3fcfe388e93a0e1380e6394e7390e3344d035ccf354d6 ++
      wordBlock 10 60 0x98a659867b9f67c9ea7997a6097e5d96e5c765d7759d5761d4749d37459e67da86b5af6b9a669daa6b1ab691a5689a36a5a06859b6759c64d92645906659a63d9865d94659956298c62d8e ++
      wordBlock 10 60 0xa5e9aa5a95a52aaa3693a4a8ca4690a3e8ba2a89a228ea1ea7aa6a6a96a8a92a3a8aa0a869fa1a779da789d6749ca739c683a0a85a12819ae6a9c26f9a66e9b6689b2679fe809fa6499a63 ++
      wordBlock 10 39 0x32ac9b29c9724c9f28c8f11c4b10c6721c8322c631fc7b1dc5f1bc6b1cc5b15c4f14b72deb76dbb6ad2a669ea769ca629b).toArray

theorem row1068_length : List.length BetaIrreducible15Expanded.m1068.bad = 819 := by decide +kernel

theorem row1068_window0 : Scalars.locatedWindow BetaIrreducible15Expanded.m1068.bad beta1betaModes.m1068.bad row1068_addresses 0 100 = true := by decide +kernel

theorem row1068_window1 : Scalars.locatedWindow BetaIrreducible15Expanded.m1068.bad beta1betaModes.m1068.bad row1068_addresses 100 100 = true := by decide +kernel

theorem row1068_window2 : Scalars.locatedWindow BetaIrreducible15Expanded.m1068.bad beta1betaModes.m1068.bad row1068_addresses 200 87 = true := by decide +kernel

theorem row1068_window3 : Scalars.locatedWindow BetaIrreducible15Expanded.m1068.bad beta1betaModes.m1068.bad row1068_addresses 287 70 = true := by decide +kernel

theorem row1068_window4 : Scalars.locatedWindow BetaIrreducible15Expanded.m1068.bad beta1betaModes.m1068.bad row1068_addresses 357 59 = true := by decide +kernel

theorem row1068_window5 : Scalars.locatedWindow BetaIrreducible15Expanded.m1068.bad beta1betaModes.m1068.bad row1068_addresses 416 53 = true := by decide +kernel

theorem row1068_window6 : Scalars.locatedWindow BetaIrreducible15Expanded.m1068.bad beta1betaModes.m1068.bad row1068_addresses 469 48 = true := by decide +kernel

theorem row1068_window7 : Scalars.locatedWindow BetaIrreducible15Expanded.m1068.bad beta1betaModes.m1068.bad row1068_addresses 517 44 = true := by decide +kernel

theorem row1068_window8 : Scalars.locatedWindow BetaIrreducible15Expanded.m1068.bad beta1betaModes.m1068.bad row1068_addresses 561 41 = true := by decide +kernel

theorem row1068_window9 : Scalars.locatedWindow BetaIrreducible15Expanded.m1068.bad beta1betaModes.m1068.bad row1068_addresses 602 39 = true := by decide +kernel

theorem row1068_window10 : Scalars.locatedWindow BetaIrreducible15Expanded.m1068.bad beta1betaModes.m1068.bad row1068_addresses 641 36 = true := by decide +kernel

theorem row1068_window11 : Scalars.locatedWindow BetaIrreducible15Expanded.m1068.bad beta1betaModes.m1068.bad row1068_addresses 677 35 = true := by decide +kernel

theorem row1068_window12 : Scalars.locatedWindow BetaIrreducible15Expanded.m1068.bad beta1betaModes.m1068.bad row1068_addresses 712 33 = true := by decide +kernel

theorem row1068_window13 : Scalars.locatedWindow BetaIrreducible15Expanded.m1068.bad beta1betaModes.m1068.bad row1068_addresses 745 32 = true := by decide +kernel

theorem row1068_window14 : Scalars.locatedWindow BetaIrreducible15Expanded.m1068.bad beta1betaModes.m1068.bad row1068_addresses 777 30 = true := by decide +kernel

theorem row1068_window15 : Scalars.locatedWindow BetaIrreducible15Expanded.m1068.bad beta1betaModes.m1068.bad row1068_addresses 807 12 = true := by decide +kernel

theorem row1068 : Scalars.Receipt GateBits.models[3]! 1068 beta1betaModes.m1068.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible15Modes.m1068) (expanded := BetaIrreducible15Expanded.m1068.bad)
    (ids := BetaPrefixes.p332) (addresses := row1068_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p332 BetaIrreducible15Book.complete1068
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1068_window0 row1068_window1) row1068_window2) row1068_window3) row1068_window4) row1068_window5) row1068_window6) row1068_window7) row1068_window8) row1068_window9) row1068_window10) row1068_window11) row1068_window12) row1068_window13) row1068_window14) row1068_window15); rw [row1068_length]; exact h))

theorem row1072 : Scalars.Receipt GateBits.models[3]! 1072 beta1betaModes.m1072.bad :=
  ScalarOrbit3x1072.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible23Book.complete1072

end Seven.GateSheet.BetaScalarReceipts7
