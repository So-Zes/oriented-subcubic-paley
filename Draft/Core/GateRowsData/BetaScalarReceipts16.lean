module

public import Draft.Core.GateRowsData.ScalarOrbit3x1162Join
public import Draft.Core.GateRowsData.BetaIrreducible18Book
public import Draft.Core.GateRowsData.BetaIrreducible18Expanded
public import Draft.Core.GateRowsData.BetaIrreducible5Book
public import Draft.Core.GateRowsData.BetaIrreducible5Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts16

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1152_addresses : Array Nat := (wordBlock 10 60 0xec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x2809f2789d2709b26899260972589525093248912408f2388d2308b22889220872188521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b86d1b06b1a8400fc3e0f43c ++
      wordBlock 10 60 0x755d474dd2745866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b5565555454d525455053d4e5354c52d4a5254851d465154450d42505404fd3e4f53c4eca1 ++
      wordBlock 10 60 0x8c6308be0e8360c82e0a8260881e068160480e02806007fdfe7f5fc7edfa7e5f87ddf67d5f47cdf27c5f07bdee7b5ec7adea7a5e879de6795e478de2785e077dde775dc76dda765d875dd6 ++
      wordBlock 10 60 0xb96e4b8ee2b86e0b7edeb76dcb6edab66d8b5ed6b56d4b4e5a9665895e569565494e529465093e4e9364c92e4a9264891e469164490e42906408fe3e8f63c8ee3a8e6388de368d6348ce32 ++
      wordBlock 10 60 0x5c1204c110400902005010000040b0280601c0300b30cbf2ecb72ccaf0ac2708c1f06c1704c0f02c0700bfefebf6fcbeefabe6f8bdef6bd6f4bcef2bc6f0bbeeebb6ecbaeeaba6e8b9ee6 ++
      wordBlock 10 60 0x43d0e42909421064110540d0c42d0714051164581505315c56154521284912c4c10c441a4681785f1745c1946418c6219c66184601685b13c4e1344712045118411080c0340f0381405416 ++
      wordBlock 10 60 0x5815e57d5d5b16b5a96955d584f93d4f13b5013f499274912548923481214ad2a4a1294751c45d1646d1a4651845514441114e5384b12d4e9344cd314dd364d5324c12f4b91f4791244d0d ++
      wordBlock 10 60 0x751d3759d5745d27b5ee7b1eb791e3785e2799e5771db761d7769d9725c871dc66f9bd705c06fdbc731cb729d073dce735c5711c3709bb6e9b96e1b75a167595665916358562569595715b ++
      wordBlock 10 60 0xb3acdb2ecab26c8b32c7b0ac1af2bbaeab9b02bfafabdaa2a789a2588e24852138b22b8ba2d8a2278aa2988a2187a1d8821f86a188721b8661785a1584a1183e107a5ea7a1e7781df779dd ++
      wordBlock 10 60 0xc8b21c831fc731bc7b1dc3b0dc330bb6ad9b62d7b5ad5b4ed4baae9ba2e7b96e3b9ae4b8ae1b82dfb72deb76dbb12c3b1ac5ae2b7ad2b3adab5acab1ac2afab2ababaadaa6aab42cfb4ad1 ++
      wordBlock 10 60 0x2dca6294a42d8b52d0b328ca204011048130380f0340c05414058170140402c0a00803024080040001807d6b59d6357d6f5ccab29ca327c6b19c6317c5716c4f14c4712c3f10c9724c8f26 ++
      wordBlock 10 60 0x3c8f83c4f03b0ef3b8eb3b4ea3d8f7364d83a0e9348d134cd7358d5340ce334cf330cb350a92a8b22c4b02bcae2b4ab2b0c9328c831ca72a0c430cc6314c1308c02fcbc2ecbe2f4ba2e4b8 ++
      wordBlock 10 60 0x699a76a1a96758f6418e6358b6318a625966559865d9b6719a665926459464d876213c4ed404fd3e4f4e5390e238ce1380de37ce7398dc374fe3f4fc3ed02405003fcfa3e4db368f43d4f3 ++
      wordBlock 10 60 0x9ba6a9b66c9a65e9765c96ddf781de775ed7b9ec7add875ddc76dd9769ea7a5e879dd6755d2745d474de478de6795e1789a268da4695b46cdb26d9b56c5b06b9af6b5ac6adaa681a16799f ++
      wordBlock 10 60 0xa468da3a86a168aa2684a0e88a1e8ca2ea2a86a0a7e9ea7682a067f9fa809f69ca6e9aa6698a5e96a5694a4e7c9ee7a9e6789de6899e6399a659926097e62986769d6749ce729c66b9c26f ++
      wordBlock 10 60 0xd1f46d1744d0f3dcfb3ccef41d0b40cff3ace737ce336cd750d3f4ed374cd2f34ccf32cc6e2b86e0b7edcb7adbb76dab66d8b5ed5b52d6b4eeaba6e8b9ee6b96e3b92a6a96a4a8e90a3e92 ++
      wordBlock 10 9 0x356d5754d4f51d4b4ad2748).toArray

theorem row1152_length : List.length BetaIrreducible5Expanded.m1152.bad = 1029 := by decide +kernel

theorem row1152_window0 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 0 100 = true := by decide +kernel

theorem row1152_window1 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 100 100 = true := by decide +kernel

theorem row1152_window2 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 200 87 = true := by decide +kernel

theorem row1152_window3 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 287 70 = true := by decide +kernel

theorem row1152_window4 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 357 59 = true := by decide +kernel

theorem row1152_window5 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 416 53 = true := by decide +kernel

theorem row1152_window6 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 469 48 = true := by decide +kernel

theorem row1152_window7 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 517 44 = true := by decide +kernel

theorem row1152_window8 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 561 41 = true := by decide +kernel

theorem row1152_window9 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 602 39 = true := by decide +kernel

theorem row1152_window10 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 641 36 = true := by decide +kernel

theorem row1152_window11 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 677 35 = true := by decide +kernel

theorem row1152_window12 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 712 33 = true := by decide +kernel

theorem row1152_window13 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 745 32 = true := by decide +kernel

theorem row1152_window14 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 777 30 = true := by decide +kernel

theorem row1152_window15 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 807 29 = true := by decide +kernel

theorem row1152_window16 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 836 28 = true := by decide +kernel

theorem row1152_window17 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 864 28 = true := by decide +kernel

theorem row1152_window18 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 892 27 = true := by decide +kernel

theorem row1152_window19 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 919 26 = true := by decide +kernel

theorem row1152_window20 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 945 25 = true := by decide +kernel

theorem row1152_window21 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 970 25 = true := by decide +kernel

theorem row1152_window22 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 995 24 = true := by decide +kernel

theorem row1152_window23 : Scalars.locatedWindow BetaIrreducible5Expanded.m1152.bad beta1betaModes.m1152.bad row1152_addresses 1019 10 = true := by decide +kernel

theorem row1152 : Scalars.Receipt GateBits.models[3]! 1152 beta1betaModes.m1152.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible5Modes.m1152) (expanded := BetaIrreducible5Expanded.m1152.bad)
    (ids := BetaPrefixes.p33) (addresses := row1152_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible5Book.complete1152
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1152_window0 row1152_window1) row1152_window2) row1152_window3) row1152_window4) row1152_window5) row1152_window6) row1152_window7) row1152_window8) row1152_window9) row1152_window10) row1152_window11) row1152_window12) row1152_window13) row1152_window14) row1152_window15) row1152_window16) row1152_window17) row1152_window18) row1152_window19) row1152_window20) row1152_window21) row1152_window22) row1152_window23); rw [row1152_length]; exact h))

theorem row1162 : Scalars.Receipt GateBits.models[3]! 1162 beta1betaModes.m1162.bad :=
  ScalarOrbit3x1162.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible18Book.complete1162

end Seven.GateSheet.BetaScalarReceipts16
