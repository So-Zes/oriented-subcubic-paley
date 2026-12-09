module

public import Draft.Core.GateRowsData.BetaIrreducible11Book
public import Draft.Core.GateRowsData.BetaIrreducible11Expanded
public import Draft.Core.GateRowsData.BetaIrreducible15Book
public import Draft.Core.GateRowsData.BetaIrreducible15Expanded
public import Draft.Core.GateRowsData.BetaIrreducible1Book
public import Draft.Core.GateRowsData.BetaIrreducible1Expanded
public import Draft.Core.GateRowsData.BetaIrreducible22Book
public import Draft.Core.GateRowsData.BetaIrreducible22Expanded
public import Draft.Core.GateRowsData.BetaIrreducible25Book
public import Draft.Core.GateRowsData.BetaIrreducible25Expanded
public import Draft.Core.GateRowsData.BetaIrreducible27Book
public import Draft.Core.GateRowsData.BetaIrreducible27Expanded
public import Draft.Core.GateRowsData.BetaIrreducible29Book
public import Draft.Core.GateRowsData.BetaIrreducible29Expanded
public import Draft.Core.GateRowsData.BetaIrreducible32Book
public import Draft.Core.GateRowsData.BetaIrreducible32Expanded
public import Draft.Core.GateRowsData.BetaIrreducible33Book
public import Draft.Core.GateRowsData.BetaIrreducible33Expanded
public import Draft.Core.GateRowsData.BetaIrreducible35Book
public import Draft.Core.GateRowsData.BetaIrreducible35Expanded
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

namespace Seven.GateSheet.BetaScalarReceipts19

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1188_addresses : Array Nat := (wordBlock 10 60 0x1843a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x4952448d22485204651845d164551444d124448e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c62 ++
      wordBlock 10 60 0x60d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d52545504b52c4ad2a4a52849d26 ++
      wordBlock 10 60 0x8962488e228862087e1e8761c86e1a865c871dc6715c470dc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6559464d926459063d8e6358c62d8a6258861d8661584 ++
      wordBlock 10 60 0x1505312c4c1344e1785d17c60148511404f124471284811844114430f83d108401043f0f03b0380d02c0c028090140601c0800c040481104c1403c100040000a3c8ee2c8ae2a8a62889e26 ++
      wordBlock 10 60 0x4691f47912445134250841d0440903405003fcfe42905418f43ccf23991043d0c42d0d438f83dcfa3e4fd3ecfc3d4f63b4eb3a8e939ce83c4f03bcee3b0e5390e31545616c5c160571645a ++
      wordBlock 10 60 0x5b96c5b5715c16759964595635895f58560579595615655d7d5f17e5fd775d97a5e17b5e5685a56b5a95b5695d5715354950545545554450d4f5394b519455354c5214a525475091d4711b ++
      wordBlock 10 60 0x8761e86e1c8561484e12846168420e83dfd7f2178620d8320b82a0981e0881a0580a018020480dfe7fd9f6799c675a3689a06859b669ab6a9a86a5a669da56919966197659735c9755d16f ++
      wordBlock 10 60 0x2c4a027cb02bc9e26c9d270992689825c92244952589424c9023c050180801c030101404c110481003c0b0300d03809028000080193a4d8ba2d8ea398de388da358d2338ca318c22f86a19 ++
      wordBlock 10 60 0x338cd330cb328c5310c930cc2380e2384c137cde374dc36cda2f8bf2f4bc300bb2e8b92e0d9354d434cd1348d835cd033cd62dcb52d8aa2a4a72a0ab2b0ae2b4a5298a2284a428cb32d0b2 ++
      wordBlock 10 60 0x5dd765ed7a5e17956d5a5715d5d5745c9735c5705b96d5bd6c55d56565585ad6a5a169541515555454953501414e53a4fd374e1354d93e4f53b4f1344bd2e4cd324c53044513448c831cc6 ++
      wordBlock 10 60 0x7b5ec7a5e879de67edfa795e478de277de1781f77d9f57d1f37e5f87c9f1761d7749d1751d3759d5741cf779dd735ce771db769d9731cb729c95916559d6657d615796058d625f57c5fd7e ++
      wordBlock 10 27 0x24b9323f9023e8f646922479164a9264490e429061b8721986a1e875eb7a9f07bdee).toArray

theorem row1188_length : List.length BetaIrreducible1Expanded.m1188.bad = 747 := by decide +kernel

theorem row1188_window0 : Scalars.locatedWindow BetaIrreducible1Expanded.m1188.bad beta1betaModes.m1188.bad row1188_addresses 0 100 = true := by decide +kernel

theorem row1188_window1 : Scalars.locatedWindow BetaIrreducible1Expanded.m1188.bad beta1betaModes.m1188.bad row1188_addresses 100 100 = true := by decide +kernel

theorem row1188_window2 : Scalars.locatedWindow BetaIrreducible1Expanded.m1188.bad beta1betaModes.m1188.bad row1188_addresses 200 87 = true := by decide +kernel

theorem row1188_window3 : Scalars.locatedWindow BetaIrreducible1Expanded.m1188.bad beta1betaModes.m1188.bad row1188_addresses 287 70 = true := by decide +kernel

theorem row1188_window4 : Scalars.locatedWindow BetaIrreducible1Expanded.m1188.bad beta1betaModes.m1188.bad row1188_addresses 357 59 = true := by decide +kernel

theorem row1188_window5 : Scalars.locatedWindow BetaIrreducible1Expanded.m1188.bad beta1betaModes.m1188.bad row1188_addresses 416 53 = true := by decide +kernel

theorem row1188_window6 : Scalars.locatedWindow BetaIrreducible1Expanded.m1188.bad beta1betaModes.m1188.bad row1188_addresses 469 48 = true := by decide +kernel

theorem row1188_window7 : Scalars.locatedWindow BetaIrreducible1Expanded.m1188.bad beta1betaModes.m1188.bad row1188_addresses 517 44 = true := by decide +kernel

theorem row1188_window8 : Scalars.locatedWindow BetaIrreducible1Expanded.m1188.bad beta1betaModes.m1188.bad row1188_addresses 561 41 = true := by decide +kernel

theorem row1188_window9 : Scalars.locatedWindow BetaIrreducible1Expanded.m1188.bad beta1betaModes.m1188.bad row1188_addresses 602 39 = true := by decide +kernel

theorem row1188_window10 : Scalars.locatedWindow BetaIrreducible1Expanded.m1188.bad beta1betaModes.m1188.bad row1188_addresses 641 36 = true := by decide +kernel

theorem row1188_window11 : Scalars.locatedWindow BetaIrreducible1Expanded.m1188.bad beta1betaModes.m1188.bad row1188_addresses 677 35 = true := by decide +kernel

theorem row1188_window12 : Scalars.locatedWindow BetaIrreducible1Expanded.m1188.bad beta1betaModes.m1188.bad row1188_addresses 712 33 = true := by decide +kernel

theorem row1188_window13 : Scalars.locatedWindow BetaIrreducible1Expanded.m1188.bad beta1betaModes.m1188.bad row1188_addresses 745 2 = true := by decide +kernel

theorem row1188 : Scalars.Receipt GateBits.models[3]! 1188 beta1betaModes.m1188.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible1Modes.m1188) (expanded := BetaIrreducible1Expanded.m1188.bad)
    (ids := BetaPrefixes.p33) (addresses := row1188_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible1Book.complete1188
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1188_window0 row1188_window1) row1188_window2) row1188_window3) row1188_window4) row1188_window5) row1188_window6) row1188_window7) row1188_window8) row1188_window9) row1188_window10) row1188_window11) row1188_window12) row1188_window13); rw [row1188_length]; exact h))

theorem row1220 : Scalars.Receipt GateBits.models[3]! 1220 beta1betaModes.m1220.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible35Modes.m1220) (expanded := BetaIrreducible35Expanded.m1220.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 7 60 0x77121417efa03c7488f9e4074e1328485091620386183868502b562b54a54274c952234280f9e2c548901e3868c16284880e18100 ++
      wordBlock 7 33 0x3672d5c3466c58326ebd71e407cd1b3064b870c2060e1a2c509080e1bd).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible35Book.complete1220
    (by decide +kernel) (by decide +kernel)

theorem row1222 : Scalars.Receipt GateBits.models[3]! 1222 beta1betaModes.m1222.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible29Modes.m1222) (expanded := BetaIrreducible29Expanded.m1222.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 48 0x76272181b7de6995d6605103b6ba2fbacaa99e69239481c65544d24503ce34c2ca242040).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible29Book.complete1222
    (by decide +kernel) (by decide +kernel)

theorem row1226 : Scalars.Receipt GateBits.models[3]! 1226 beta1betaModes.m1226.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible33Modes.m1226) (expanded := BetaIrreducible33Expanded.m1226.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 60 0xa5f75e71b699617595103141002b27a689238a696084b28d30314400206aa689d44d24503ce2481c61440c2040 ++
      wordBlock 6 3 0x2ba27).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible33Book.complete1226
    (by decide +kernel) (by decide +kernel)

def row1228_addresses : Array Nat := (wordBlock 8 60 0x999897968d8c8b8a4f4e4d4c4b4a494847464544434241403f3e3d3c292827262524232221201f1e1d1c1b1a191811100f0e0d0c0b0a090807060100 ++
      wordBlock 8 60 0x8281807d7c7877767f7e7b797a3a36353b39383734332b2a3231302f2c2e2d1214130c0b0a090e0d0608070203b1b0afaeadacabaaa2a1a09f9e9d9c ++
      wordBlock 8 60 0x5e605d5c5b5a595352515058575655541517160a090e0d0c0b0706080504c7c8c6c5c4c1c3c2a9a8a3a6a5a7a49a969897918e908f87868988858483 ++
      wordBlock 8 45 0xbec0bdbfbcbbbab9b8b7b5b3b2b4b69b9796989594939271757473726f706e6c6d6b6a64666563626968675f61).toArray

theorem row1228_length : List.length BetaIrreducible27Expanded.m1228.bad = 225 := by decide +kernel

theorem row1228_window0 : Scalars.locatedWindow BetaIrreducible27Expanded.m1228.bad beta1betaModes.m1228.bad row1228_addresses 0 100 = true := by decide +kernel

theorem row1228_window1 : Scalars.locatedWindow BetaIrreducible27Expanded.m1228.bad beta1betaModes.m1228.bad row1228_addresses 100 100 = true := by decide +kernel

theorem row1228_window2 : Scalars.locatedWindow BetaIrreducible27Expanded.m1228.bad beta1betaModes.m1228.bad row1228_addresses 200 25 = true := by decide +kernel

theorem row1228 : Scalars.Receipt GateBits.models[3]! 1228 beta1betaModes.m1228.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible27Modes.m1228) (expanded := BetaIrreducible27Expanded.m1228.bad)
    (ids := BetaPrefixes.p331) (addresses := row1228_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible27Book.complete1228
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1228_window0 row1228_window1) row1228_window2); rw [row1228_length]; exact h))

theorem row1230 : Scalars.Receipt GateBits.models[3]! 1230 beta1betaModes.m1230.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible15Modes.m1230) (expanded := BetaIrreducible15Expanded.m1230.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 5 45 0x19aded38c1f2004a410f56ade8c5b543100242e2f6ab928398a418820).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible15Book.complete1230
    (by decide +kernel) (by decide +kernel)

def row1234_addresses : Array Nat := (wordBlock 7 60 0x366478e182c4912034506101f569d19f362c38193160bd72d58ad529509d325488d1214060b962a50992224078e1a3058a1208080 ++
      wordBlock 7 60 0x9729fc07cf1dbd74ddc396cd19b5182c890143c7091a0c205efdba75e7932e3bd7ed54ab6eedcaf62b59a54e7ce9b4681c3e78e9a ++
      wordBlock 7 18 0x3872dfc776dd9ae3c6991624385064c8).toArray

theorem row1234_length : List.length BetaIrreducible22Expanded.m1234.bad = 138 := by decide +kernel

theorem row1234_window0 : Scalars.locatedWindow BetaIrreducible22Expanded.m1234.bad beta1betaModes.m1234.bad row1234_addresses 0 100 = true := by decide +kernel

theorem row1234_window1 : Scalars.locatedWindow BetaIrreducible22Expanded.m1234.bad beta1betaModes.m1234.bad row1234_addresses 100 38 = true := by decide +kernel

theorem row1234 : Scalars.Receipt GateBits.models[3]! 1234 beta1betaModes.m1234.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible22Modes.m1234) (expanded := BetaIrreducible22Expanded.m1234.bad)
    (ids := BetaPrefixes.p33) (addresses := row1234_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible22Book.complete1234
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1234_window0 row1234_window1); rw [row1234_length]; exact h))

def row1236_addresses : Array Nat := (wordBlock 9 60 0x361acd4693419ccc653218cc4613017cbc5d2e16cb44a249208e46229108642209007e3e1e8f0763a1c8e06e361a8d066200f8783a1c0d8502612088401e04018080200 ++
      wordBlock 9 60 0x60341c0a05bd9eaf479bc9e2f077bb9daec75ba9d2de6eb71b6da6cb61aed66ab51a6d268b419ece66b3196ca64b218ec662b1186c260b00ec753a1cce471381bcdc6d ++
      wordBlock 9 60 0x5d2e172b7592d96ab459ab962b057ab15aa451a9556aa542a54ea62b964b0562a950a451299409e4c259389a381b8d86a34198ec7439180c8622e178b42c150b860321a ++
      wordBlock 9 60 0x108904626128240e080281a35198c45e391b8b4562913894421f117439dcce57238dc4e17037d9ece66b3196c96531d90c669b51a2d26830580c56230d84bd5e2ed7ebe ++
      wordBlock 9 60 0x4ca793a9c4da6930974b2452a9449a4944a050a7d208f44a21148e46a1d0c8b46211068242a05007d3f9f8f87b3c1dcf4791a8d0663b1d0e470371b09c562a140a45822 ++
      wordBlock 9 45 0x10783426110e86c16090c8542e070280bedf9007fbf9fafa7cbe1eec96531d90c66a34da4d1683399ecc66b2d86c260b018ac4).toArray

theorem row1236_length : List.length BetaIrreducible11Expanded.m1236.bad = 345 := by decide +kernel

theorem row1236_window0 : Scalars.locatedWindow BetaIrreducible11Expanded.m1236.bad beta1betaModes.m1236.bad row1236_addresses 0 100 = true := by decide +kernel

theorem row1236_window1 : Scalars.locatedWindow BetaIrreducible11Expanded.m1236.bad beta1betaModes.m1236.bad row1236_addresses 100 100 = true := by decide +kernel

theorem row1236_window2 : Scalars.locatedWindow BetaIrreducible11Expanded.m1236.bad beta1betaModes.m1236.bad row1236_addresses 200 87 = true := by decide +kernel

theorem row1236_window3 : Scalars.locatedWindow BetaIrreducible11Expanded.m1236.bad beta1betaModes.m1236.bad row1236_addresses 287 58 = true := by decide +kernel

theorem row1236 : Scalars.Receipt GateBits.models[3]! 1236 beta1betaModes.m1236.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible11Modes.m1236) (expanded := BetaIrreducible11Expanded.m1236.bad)
    (ids := BetaPrefixes.p33) (addresses := row1236_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible11Book.complete1236
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1236_window0 row1236_window1) row1236_window2) row1236_window3); rw [row1236_length]; exact h))

def row1244_addresses : Array Nat := (wordBlock 8 60 0x605f5e5d5c5b5a595857564e4d4c4b4a494847464544434241403f342b2a292827262524232221201f1e16100f0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0xa06070504c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeada2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a8988878685846261 ++
      wordBlock 8 60 0x9694927c80817f7e7d7a7b797783827851504f5554535244434241403f4746453e333231302e2f2d2c2221231e201f1d1514121113020003010b0908 ++
      wordBlock 8 60 0x60502030100090b080af0eeecebf1efedeae6f7f5f3f8f6f4f2e9e7e8e5e3e4aba9a7a6acaaa8a5a3a4908e8c918f8d8b8987858a88868497959398 ++
      wordBlock 8 60 0x928e918d908c8f8b706c6d6f6e6b7675746a7372716564636968676641403f4746454443423d3c3b3a39373836352123221f1e201c1b191a18170704 ++
      wordBlock 8 45 0xd4d7d3d2d6d1d5d0e2dee1dde0dcdfdbcfcecddad9d8c8cbc7c6cac5c9c4c3cc878a8689858884959894979396).toArray

theorem row1244_length : List.length BetaIrreducible32Expanded.m1244.bad = 345 := by decide +kernel

theorem row1244_window0 : Scalars.locatedWindow BetaIrreducible32Expanded.m1244.bad beta1betaModes.m1244.bad row1244_addresses 0 100 = true := by decide +kernel

theorem row1244_window1 : Scalars.locatedWindow BetaIrreducible32Expanded.m1244.bad beta1betaModes.m1244.bad row1244_addresses 100 100 = true := by decide +kernel

theorem row1244_window2 : Scalars.locatedWindow BetaIrreducible32Expanded.m1244.bad beta1betaModes.m1244.bad row1244_addresses 200 87 = true := by decide +kernel

theorem row1244_window3 : Scalars.locatedWindow BetaIrreducible32Expanded.m1244.bad beta1betaModes.m1244.bad row1244_addresses 287 58 = true := by decide +kernel

theorem row1244 : Scalars.Receipt GateBits.models[3]! 1244 beta1betaModes.m1244.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible32Modes.m1244) (expanded := BetaIrreducible32Expanded.m1244.bad)
    (ids := BetaPrefixes.p33) (addresses := row1244_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible32Book.complete1244
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1244_window0 row1244_window1) row1244_window2) row1244_window3); rw [row1244_length]; exact h))

def row1246_addresses : Array Nat := (wordBlock 10 60 0x1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c520dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e05c160541003c0a0240300800 ++
      wordBlock 10 60 0x4f53c4ed3a4e5384dd364d5164551444d124451043d0e4350c42d0a4250841d064150440d02405003fcfe3f4fc39ce6394e438ce2384e037cde1dc761d4741cc721c4701bc6e1b46c1ac6a ++
      wordBlock 10 60 0x593649916418f6398d6318b62989621876198561183609816017f5f97d5f17b5e9795e1775d9755d1735c9715c16f5b96d5b16b53d4e5354c52d4a5254851d465154450d42505404fd3e ++
      wordBlock 10 60 0x324c8374dc368db364d835cc7318c4314c3308c12e0c02fcbe2f4b92f0bb2e84f1384d1304b118511404a1244712045110431083b0e8390e0411003f0f83d0f01d0701b044120380d02007 ++
      wordBlock 10 60 0x545505655855d5654955551534cd314bd344c9304b92d4ad2949d2c4a928499054110240d0641cff405003f4fc3f8ef3b8f03c4ed3b0ea3ace83a4d6354d434cd2344d033cce334cc32cca ++
      wordBlock 10 60 0x14047bded7adf17c1ee7b1ea7a1e6791e979de578dfe7f1fa801ff7f5fb7e5f77d5f37e1f67d1f2789df785e0761de771dd76dd976968599635a56759564589605795c5855f5755b5a95a ++
      wordBlock 10 60 0x29ca6288b52dcb42d8b32c8b127c9e280a12749b270932489a2649825895250972348c22c8a224912408f22087214862388420c821fc7e1f47c1ec7a1e4782048006819060130500b03006 ++
      wordBlock 10 60 0x6799865d96655946759c66d9a66522495214912048d1f4791a475194711846d174090341d0641105400ff404fc3f8fd3e0fb3e4fa3dcf63d4f43c8f32c0af2b4ae2b0ab2a8a5290a32a4a8 ++
      wordBlock 10 57 0x1c4721c371dc6709c5705bd701bc6fdbb6f9ba74dd7749d6755d1751d0731cf72dce729cd725b96e1b76d9b26c5af6c1b56d1b36a5ad6a1ac69dab6a9a6689a5685a4681a367dae).toArray

theorem row1246_length : List.length BetaIrreducible25Expanded.m1246.bad = 537 := by decide +kernel

theorem row1246_window0 : Scalars.locatedWindow BetaIrreducible25Expanded.m1246.bad beta1betaModes.m1246.bad row1246_addresses 0 100 = true := by decide +kernel

theorem row1246_window1 : Scalars.locatedWindow BetaIrreducible25Expanded.m1246.bad beta1betaModes.m1246.bad row1246_addresses 100 100 = true := by decide +kernel

theorem row1246_window2 : Scalars.locatedWindow BetaIrreducible25Expanded.m1246.bad beta1betaModes.m1246.bad row1246_addresses 200 87 = true := by decide +kernel

theorem row1246_window3 : Scalars.locatedWindow BetaIrreducible25Expanded.m1246.bad beta1betaModes.m1246.bad row1246_addresses 287 70 = true := by decide +kernel

theorem row1246_window4 : Scalars.locatedWindow BetaIrreducible25Expanded.m1246.bad beta1betaModes.m1246.bad row1246_addresses 357 59 = true := by decide +kernel

theorem row1246_window5 : Scalars.locatedWindow BetaIrreducible25Expanded.m1246.bad beta1betaModes.m1246.bad row1246_addresses 416 53 = true := by decide +kernel

theorem row1246_window6 : Scalars.locatedWindow BetaIrreducible25Expanded.m1246.bad beta1betaModes.m1246.bad row1246_addresses 469 48 = true := by decide +kernel

theorem row1246_window7 : Scalars.locatedWindow BetaIrreducible25Expanded.m1246.bad beta1betaModes.m1246.bad row1246_addresses 517 20 = true := by decide +kernel

theorem row1246 : Scalars.Receipt GateBits.models[3]! 1246 beta1betaModes.m1246.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible25Modes.m1246) (expanded := BetaIrreducible25Expanded.m1246.bad)
    (ids := BetaPrefixes.p331) (addresses := row1246_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible25Book.complete1246
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1246_window0 row1246_window1) row1246_window2) row1246_window3) row1246_window4) row1246_window5) row1246_window6) row1246_window7); rw [row1246_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts19
