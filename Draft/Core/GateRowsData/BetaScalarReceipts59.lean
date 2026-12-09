module

public import Draft.Core.GateRowsData.ScalarOrbit3x3242Join
public import Draft.Core.GateRowsData.BetaIrreducible17Book
public import Draft.Core.GateRowsData.BetaIrreducible17Expanded
public import Draft.Core.GateRowsData.BetaIrreducible31Book
public import Draft.Core.GateRowsData.BetaIrreducible31Expanded
public import Draft.Core.GateRowsData.BetaIrreducible3Book
public import Draft.Core.GateRowsData.BetaIrreducible3Expanded
public import Draft.Core.GateRowsData.BetaIrreducible6Book
public import Draft.Core.GateRowsData.BetaIrreducible6Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts59

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3222_addresses : Array Nat := (wordBlock 10 60 0x2a4a829ca62946519063188611805f1785d1705b16859160571585515053148511403c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a03c0e0340c02c0a0240801c060140400c00 ++
      wordBlock 10 60 0x5555454d52545505350440d02405003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf23c4f03bcee34cd2344d033cce334cc32cca324c831cc6314c430cc2304c02fcbe2f4bc2ecba2bcae2b4ac ++
      wordBlock 10 60 0x6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d62 ++
      wordBlock 10 60 0xaf6bcaeebaae6b8a9ea6a96a4a8ea2a869ea7698a5e0f83a0d8320b82a098220781a058120380a01801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1a869da6695a468da2685a067d9e ++
      wordBlock 10 60 0xcbb2dcb32bcab29ca327c9b25c9323c8aecbaeeaba6e8b9ee6b96e4b8ee2b86e0b7edeb76dcb6edab66d8b5ed6b56d4b4ed2b46d0b3eceb36ccb2ecab26c8b1ec6b16c4b0ec2b06c0afebe ++
      wordBlock 10 60 0x118431104210440128490f43e064140681805c1605413048110401c06c02d4b51d434fd3b4dd334bd2b49d2347d1b45d1343d0b41d033fcfb3dcf33bceb39ce337cdb35cd333ccb31cc32f ++
      wordBlock 10 60 0x36cda360d73acea39ce63b4ec3a4e8390e538ce2364d6354d42e0b62e4b72acaa298a529ca0288a127c9e2749c2649a25c9826c952589424c9228ca42409123c3f13c4e1344c12c4711448 ++
      wordBlock 10 60 0x7bde977de0701c2705ba6edb96e1be6fdbd6f1b76d9b56d1ad6b1ab6a9a957d615815e5755c5394b5294c4e9494f53c511435214751546505425013f4f93b4e1394dd36380df384de374dc ++
      wordBlock 10 60 0xa2a88a26809fe7e9f67c9ee7a9e2799dddc76dd9769d8739cd729d073dcc72dc971dc6779dd74dd175dd6751d5749c8711c570db36c9b16bdb06b9e57a1e7799e478de1789ee7b5ec7adea ++
      wordBlock 10 60 0xc5b14c4709c8321c7f1ec771cc4f12c370ec330bc430fc2b08c1ef5bd2f3bc2efbc6eebb6f2ad6b7adab3ad2b2ac6a0a7e9ca6e86a1e85a0e82a1281a5a94a5693a4a91a368ca3e8ea428b ++
      wordBlock 10 60 0xfa3e7f93e6f97e2f57d4f5bd1f4fd2f07bff03befa7cef43cff23c9f1fc6f33cdf2fcaf17c4f0fc2eebbbef7bcee704c1706c0f00c0b01bfefcbeef9bdef8bdafebf6fac6317c571bc6b19 ++
      wordBlock 10 60 0x2248a220872148420c822047e1f47c1ec7a1e4691dc761e0681b4731d4741c8711c06f1b86c1ac6a198670902309c22084260941f0801e074290a001f7fe1f83def77dbf6bd8f73d9f5fe3 ++
      wordBlock 10 60 0x4d5344cd2e4c5324bd304b12d4ad2a4a12947d20485224310f4390d4290b425084791d4711b45d16469154651844d144491141d10419052d0b32d4b22c0b1294a72988e2348b230801fc86 ++
      wordBlock 10 60 0x8ae398a62a8a25695626896278924b92a4991e4891a5494e529465093e4d93a4c916448862388a1a866178622087e1d87a1c86e16856148461284e105595b569585655753d274992549123 ++
      wordBlock 10 60 0xaaaa8aa69aa66769d2759ce719ca709a66e9be6c9b66b9a26799a659aa629926198e6097e5e9765c96a599625b95e378e2368d6349023f8fa4390a3d9063c8ce328ee3a8b62c8c2318be2e ++
      wordBlock 10 60 0xe2363d8760d8b5fd7b5cd7784e0f87e0782e0386e177fdc36fdaf6edb76adb369dfb68df37dde77bdeb78d9f66ddb77dd375dcf71dcb65d935bd6b59d5f56d5355d4f58abeb0abaabab6ac ++
      wordBlock 10 48 0xe93a7e9ba5e8fb6ed7b4edfb3ecbacec3b1ebfaeeb7abea7a8eaba0e87a2e7b9de7f9cee399e6f9ae4b91e3f90e6397e5796e5393e3b8de2b89e338b).toArray

theorem row3222_length : List.length BetaIrreducible3Expanded.m3222.bad = 1008 := by decide +kernel

theorem row3222_window0 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 0 100 = true := by decide +kernel

theorem row3222_window1 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 100 100 = true := by decide +kernel

theorem row3222_window2 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 200 87 = true := by decide +kernel

theorem row3222_window3 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 287 70 = true := by decide +kernel

theorem row3222_window4 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 357 59 = true := by decide +kernel

theorem row3222_window5 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 416 53 = true := by decide +kernel

theorem row3222_window6 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 469 48 = true := by decide +kernel

theorem row3222_window7 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 517 44 = true := by decide +kernel

theorem row3222_window8 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 561 41 = true := by decide +kernel

theorem row3222_window9 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 602 39 = true := by decide +kernel

theorem row3222_window10 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 641 36 = true := by decide +kernel

theorem row3222_window11 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 677 35 = true := by decide +kernel

theorem row3222_window12 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 712 33 = true := by decide +kernel

theorem row3222_window13 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 745 32 = true := by decide +kernel

theorem row3222_window14 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 777 30 = true := by decide +kernel

theorem row3222_window15 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 807 29 = true := by decide +kernel

theorem row3222_window16 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 836 28 = true := by decide +kernel

theorem row3222_window17 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 864 28 = true := by decide +kernel

theorem row3222_window18 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 892 27 = true := by decide +kernel

theorem row3222_window19 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 919 26 = true := by decide +kernel

theorem row3222_window20 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 945 25 = true := by decide +kernel

theorem row3222_window21 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 970 25 = true := by decide +kernel

theorem row3222_window22 : Scalars.locatedWindow BetaIrreducible3Expanded.m3222.bad beta1betaModes.m3222.bad row3222_addresses 995 13 = true := by decide +kernel

theorem row3222 : Scalars.Receipt GateBits.models[3]! 3222 beta1betaModes.m3222.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible3Modes.m3222) (expanded := BetaIrreducible3Expanded.m3222.bad)
    (ids := BetaPrefixes.p331) (addresses := row3222_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible3Book.complete3222
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3222_window0 row3222_window1) row3222_window2) row3222_window3) row3222_window4) row3222_window5) row3222_window6) row3222_window7) row3222_window8) row3222_window9) row3222_window10) row3222_window11) row3222_window12) row3222_window13) row3222_window14) row3222_window15) row3222_window16) row3222_window17) row3222_window18) row3222_window19) row3222_window20) row3222_window21) row3222_window22); rw [row3222_length]; exact h))

def row3241_addresses : Array Nat := (wordBlock 9 60 0x3b1a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a25027938582b150a45027130944814098482210078381a0c058281208038180a04018080200 ++
      wordBlock 9 60 0x1808020002811e0ef773b5d8eb753a5d0e773395bede6eb71b6da6cb61aed66aad166b258ac15eae56ab156aa54aa142a04fa793a9c4da6932984ba58f87b3d1e4f077 ++
      wordBlock 9 60 0x4aa51269248a411e6d361d4e873391c4e06f371acae562a950bc5f2e970b45b2c960a25027938a65226134964a249208e462287c3c1d0e06c46221088034190c0542c17 ++
      wordBlock 9 60 0x190c4602d170bc02000281006028643617098441a0b0785412050371b91c4e170359aada6cb61aed469b499ece66335a2d065b2992c853a9948a352a8934994da5d2c98 ++
      wordBlock 9 60 0x4ca6d34964c25d1c8d4622d10894521d0c854220d0481401fcfc7d2d16cb2582b15caa542f978ba5c27938a652289408242200fc88431f0f478371b0d468331d8e87238 ++
      wordBlock 9 42 0x203007fbf5f8f97dbe9fcf87bbd9eaf479bc9e2d86bb59aada6cb198ec561b1184c1602fd7cbd5daf174b95b2e16eb5).toArray

theorem row3241_length : List.length BetaIrreducible17Expanded.m3241.bad = 342 := by decide +kernel

theorem row3241_window0 : Scalars.locatedWindow BetaIrreducible17Expanded.m3241.bad beta1betaModes.m3241.bad row3241_addresses 0 100 = true := by decide +kernel

theorem row3241_window1 : Scalars.locatedWindow BetaIrreducible17Expanded.m3241.bad beta1betaModes.m3241.bad row3241_addresses 100 100 = true := by decide +kernel

theorem row3241_window2 : Scalars.locatedWindow BetaIrreducible17Expanded.m3241.bad beta1betaModes.m3241.bad row3241_addresses 200 87 = true := by decide +kernel

theorem row3241_window3 : Scalars.locatedWindow BetaIrreducible17Expanded.m3241.bad beta1betaModes.m3241.bad row3241_addresses 287 55 = true := by decide +kernel

theorem row3241 : Scalars.Receipt GateBits.models[3]! 3241 beta1betaModes.m3241.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible17Modes.m3241) (expanded := BetaIrreducible17Expanded.m3241.bad)
    (ids := BetaPrefixes.p33) (addresses := row3241_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible17Book.complete3241
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3241_window0 row3241_window1) row3241_window2) row3241_window3); rw [row3241_length]; exact h))

theorem row3242 : Scalars.Receipt GateBits.models[3]! 3242 beta1betaModes.m3242.bad :=
  ScalarOrbit3x3242.receipt (ids := BetaPrefixes.p332)
    BetaScalarPrefixes.p332 BetaIrreducible31Book.complete3242

def row3243_addresses : Array Nat := (wordBlock 8 60 0x5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a39383736353433323130100f0e0d0c0b0a090807060504030200 ++
      wordBlock 8 60 0x4244433c3e3d3638373032312e2b2c292f2d2a282624222725232101a09f9e9d9c9b9a99989796959493929071706f6e6d6c6b6a6968676665646160 ++
      wordBlock 8 60 0xbdbbb9b7b4b5b2b8b6b3b1918e8c8a8f8d8b898785838886848263625f5e5456554e504f484a495759585153524b4d4c4547463f4140393b3a333534 ++
      wordBlock 8 60 0x505857594c4b4d55545649484a5251534645473a393b434244373638403f413433353d3c3e3130321c201f1b1e1a1d191518141713161211bebcbabf ++
      wordBlock 8 36 0xadb0acafabaeaaa5a9a8a4a7a3a6a2a17e817d807c7f7b777a767975787473725d5c4f4e).toArray

theorem row3243_length : List.length BetaIrreducible6Expanded.m3243.bad = 276 := by decide +kernel

theorem row3243_window0 : Scalars.locatedWindow BetaIrreducible6Expanded.m3243.bad beta1betaModes.m3243.bad row3243_addresses 0 100 = true := by decide +kernel

theorem row3243_window1 : Scalars.locatedWindow BetaIrreducible6Expanded.m3243.bad beta1betaModes.m3243.bad row3243_addresses 100 100 = true := by decide +kernel

theorem row3243_window2 : Scalars.locatedWindow BetaIrreducible6Expanded.m3243.bad beta1betaModes.m3243.bad row3243_addresses 200 76 = true := by decide +kernel

theorem row3243 : Scalars.Receipt GateBits.models[3]! 3243 beta1betaModes.m3243.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible6Modes.m3243) (expanded := BetaIrreducible6Expanded.m3243.bad)
    (ids := BetaPrefixes.p33) (addresses := row3243_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible6Book.complete3243
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3243_window0 row3243_window1) row3243_window2); rw [row3243_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts59
