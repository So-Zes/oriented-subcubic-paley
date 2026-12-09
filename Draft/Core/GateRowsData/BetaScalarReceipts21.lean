module

public import Draft.Core.GateRowsData.ScalarOrbit3x1308Join
public import Draft.Core.GateRowsData.BetaIrreducible20Book
public import Draft.Core.GateRowsData.BetaIrreducible20Expanded
public import Draft.Core.GateRowsData.BetaIrreducible4Book
public import Draft.Core.GateRowsData.BetaIrreducible4Expanded
public import Draft.Core.GateRowsData.BetaIrreducible9Book
public import Draft.Core.GateRowsData.BetaIrreducible9Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts21

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1306_addresses : Array Nat := (wordBlock 10 60 0x1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc220842007c160541404c120441003c0e0340c02c0a0240400400 ++
      wordBlock 10 60 0x4fd3e4f53c4cd324c5304bd2e4b52c49d264952448d22485202d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c661946418c621846017c5e1745c16c5a ++
      wordBlock 10 60 0x70dc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a465d966559463d8e6358c5ed7a5e5785dd765c5705bd6e5254851d465154450d4250540 ++
      wordBlock 10 60 0x88a218821f87a1d8721b86a198621785a158521384a118420f83a0d8320b82a098220781a058120380a01801ff7f9fd7f1fb7e9f97e1f77d9f57d1f37c9f17c1ef7b9ed7b1eb7a9c6715c4 ++
      wordBlock 10 60 0x1c8711a0671b06b1a8690c8310c02f0781d06819060170701b028090380d0300b0200300af0bbeeebb6ecbaeeaba6e8b9ed6b56d4b4ed2b46d0b3eceb36ccb2ecab26c8b1ec2b06be89223 ++
      wordBlock 10 60 0x46518449114410f4390d42d0c42909421074150625895244922388d2308b2408f2248a2208721885268992609725093210832007f208811f87c1ec7d1d0731c06f1b86d1e8791d8751e077 ++
      wordBlock 10 60 0x725a0685a268d9264d916418b629886258661d745cd755c96d5b1675996b5a9695a1655916158163589394e13b4e9374d9354d1294a12248d20485254911f4791a46d1745915451134751c ++
      wordBlock 10 60 0xa7a9ba6a97a5a99a6290a3e8ea368ca1e88a5694a4a91a4e8ba2a89a1686a1283795e1789e0791e3769d9759d7755e87a5e7799df779dd771db761ce73dd1741ca72dc871dd2751d3735cc ++
      wordBlock 10 60 0xc4712c430fc330bc3b0db96e6b8ee4b8ae1b7ee0b76deb6edcb66dab62d7b0ec4afebaaeeb8ae6b7adab4ad6b3acaafabaadab2a7a9aa9aa2aaaaea3a8aa4a969ca76bcaf6b0ac6a1a829f ++
      wordBlock 10 60 0x358df378dd370d5350d3348cf338d1340cc334cb328c9320c3308c1300c7318bd2f0bf2f8c5310b92e0bb2e8b72d82e0b42c0ac2408c2809c260942a0a40c02c0a0240e0340701805c4f14 ++
      wordBlock 10 60 0x5555453d4e545505354c52d4a4ad2a485204912548923400ff411033f8fd3f0fb3e8f93e102404f53d0f73d8f13c0ef3b8f33c8ed3b0ea3acdb368e93a0e7398e5390e3388e1380d9360d7 ++
      wordBlock 10 60 0x8f64691e398ea3890a43916448d6348de368ce418ae2c8a62a8c6328a2278ba2f8c2268962d6759c6799f6699b661996018161185609835f97d5fd7c5755c56d5a5655857d5e55d5654d52 ++
      wordBlock 10 60 0x9ae699966699e68a0a819ea799f27b9fa7d9fe809de789da7598e649ce7498a619c6729be709825f97a5d9725b95a5796a599625093e549564d9324e94e5194a489264a92e408fa3f8ee3c ++
      wordBlock 10 33 0x30ac2707c2305c1b01c0b04c0efcbeeffc02fdbfafabe6f8bdef4bcef5bdaf1bcac5b1ac09b66e9b26a).toArray

theorem row1306_length : List.length BetaIrreducible20Expanded.m1306.bad = 813 := by decide +kernel

theorem row1306_window0 : Scalars.locatedWindow BetaIrreducible20Expanded.m1306.bad beta1betaModes.m1306.bad row1306_addresses 0 100 = true := by decide +kernel

theorem row1306_window1 : Scalars.locatedWindow BetaIrreducible20Expanded.m1306.bad beta1betaModes.m1306.bad row1306_addresses 100 100 = true := by decide +kernel

theorem row1306_window2 : Scalars.locatedWindow BetaIrreducible20Expanded.m1306.bad beta1betaModes.m1306.bad row1306_addresses 200 87 = true := by decide +kernel

theorem row1306_window3 : Scalars.locatedWindow BetaIrreducible20Expanded.m1306.bad beta1betaModes.m1306.bad row1306_addresses 287 70 = true := by decide +kernel

theorem row1306_window4 : Scalars.locatedWindow BetaIrreducible20Expanded.m1306.bad beta1betaModes.m1306.bad row1306_addresses 357 59 = true := by decide +kernel

theorem row1306_window5 : Scalars.locatedWindow BetaIrreducible20Expanded.m1306.bad beta1betaModes.m1306.bad row1306_addresses 416 53 = true := by decide +kernel

theorem row1306_window6 : Scalars.locatedWindow BetaIrreducible20Expanded.m1306.bad beta1betaModes.m1306.bad row1306_addresses 469 48 = true := by decide +kernel

theorem row1306_window7 : Scalars.locatedWindow BetaIrreducible20Expanded.m1306.bad beta1betaModes.m1306.bad row1306_addresses 517 44 = true := by decide +kernel

theorem row1306_window8 : Scalars.locatedWindow BetaIrreducible20Expanded.m1306.bad beta1betaModes.m1306.bad row1306_addresses 561 41 = true := by decide +kernel

theorem row1306_window9 : Scalars.locatedWindow BetaIrreducible20Expanded.m1306.bad beta1betaModes.m1306.bad row1306_addresses 602 39 = true := by decide +kernel

theorem row1306_window10 : Scalars.locatedWindow BetaIrreducible20Expanded.m1306.bad beta1betaModes.m1306.bad row1306_addresses 641 36 = true := by decide +kernel

theorem row1306_window11 : Scalars.locatedWindow BetaIrreducible20Expanded.m1306.bad beta1betaModes.m1306.bad row1306_addresses 677 35 = true := by decide +kernel

theorem row1306_window12 : Scalars.locatedWindow BetaIrreducible20Expanded.m1306.bad beta1betaModes.m1306.bad row1306_addresses 712 33 = true := by decide +kernel

theorem row1306_window13 : Scalars.locatedWindow BetaIrreducible20Expanded.m1306.bad beta1betaModes.m1306.bad row1306_addresses 745 32 = true := by decide +kernel

theorem row1306_window14 : Scalars.locatedWindow BetaIrreducible20Expanded.m1306.bad beta1betaModes.m1306.bad row1306_addresses 777 30 = true := by decide +kernel

theorem row1306_window15 : Scalars.locatedWindow BetaIrreducible20Expanded.m1306.bad beta1betaModes.m1306.bad row1306_addresses 807 6 = true := by decide +kernel

theorem row1306 : Scalars.Receipt GateBits.models[3]! 1306 beta1betaModes.m1306.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible20Modes.m1306) (expanded := BetaIrreducible20Expanded.m1306.bad)
    (ids := BetaPrefixes.p331) (addresses := row1306_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible20Book.complete1306
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1306_window0 row1306_window1) row1306_window2) row1306_window3) row1306_window4) row1306_window5) row1306_window6) row1306_window7) row1306_window8) row1306_window9) row1306_window10) row1306_window11) row1306_window12) row1306_window13) row1306_window14) row1306_window15); rw [row1306_length]; exact h))

theorem row1308 : Scalars.Receipt GateBits.models[3]! 1308 beta1betaModes.m1308.bad :=
  ScalarOrbit3x1308.receipt (ids := BetaPrefixes.p331)
    BetaScalarPrefixes.p331 BetaIrreducible9Book.complete1308

def row1314_addresses : Array Nat := (wordBlock 10 60 0xec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x2589525093248912408f2388d2308b22889220872188521083208812006017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c ++
      wordBlock 10 60 0x5354c52d4a5254851d465154450d42505404fd3e4f53c4ed224852047d1e4751c46d1a4651845d164551444d124451043d0e4350c42d0a4250841d06414a12809f2789d2709b2689926097 ++
      wordBlock 10 60 0x725c871dc6715c470dc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d4e ++
      wordBlock 10 60 0xb16c4b0ec2b06338ca318c22f8ba2d8b22b8aa298a22789a258922388a218821f87a1d8721b86a198621785a158521384a118420f83a0d8320b82a098220774dd2745d073dce735cc72dca ++
      wordBlock 10 60 0xc5714c4f12c4710beefabe6f8bdef6bd6f4bcef2bc6f0bbeeebb6ecbaeeaba6e8b9ee6b96e4b8ee2b86e0b7edeb76dcb6edab66d8b5ed6b56d4b4ed2b46d0b3eceb36ccb2ecab26c8b1ec6 ++
      wordBlock 10 60 0x500d0300f04410038401043f0f83d0f0350d02f0b82c0b42b0a8330c8310c01b06819060230881f0741e07021080070180b0280902001000050100300b20c7f1ec771cc6f1ac6718c5f16 ++
      wordBlock 10 60 0x3e0f73c8f13c0ef3d8f53d0f3390e31f47c1d4741cc711c07219865190631fc7e1e4781ec7a1dc761bc6e1b46c1ac6a1a4671a0611883a0ec390e0370d8290a02709825090130481705815 ++
      wordBlock 10 60 0x6198560d845f97d5f17b4c9314c12f4a52a49d284952648d244e9394e1374d9354cd344b12b4b92d419054250a41d083e4ec3acee3b4e839ce6394e93a90440cfd3f102404ff3f9003ecfa ++
      wordBlock 10 60 0x81a0581203809ff7f9fd806007f1ee7b5f07bde1789dc775e077dde769db765d8759d7751d56759e66d9c6819f65193659956418f6499166999661976318b62989609816017f6398d62187 ++
      wordBlock 10 60 0xabea9aaaa8a9ea6a8aa3a92a5a82a1afabdae2b9afec0af2bbaeab6adeacaaeaeab69fa7a9ba6a9da7296a5697a5298a65fa7edf97e1f67ddf57d1f17cdf2791e6795e37b1eb7a9e97a1e7 ++
      wordBlock 10 60 0xc1302c0f00c070fc3b06c1708c1efebfefcbf6deb76dcb6edab66d8b5ed6b46d0b3acfb36ccb2acbb26c4b0ec2b06e7b9ae4b96e3b8ae0b86dfb4ed2b56d4b1ac5b22c7ac6b0aceb2ad6b4 ++
      wordBlock 10 60 0xdc3604c120340c0440f0400e05c16054140cc320c4300d4340b02b0b42a0bc2e0240801c0602c0a00c020040001404d3f4ed374cd2f4ad2748d5b55d5353d4752d4347d1b0cc370bc270a ++
      wordBlock 10 60 0x304af2b8c02fcbd2f8bc2ecad2b0ab2a8ba2e4a5290a7298a92a0b82dcb62d4b42ccb02c8b128ca20a02909c2609424100410fc3e0f43c08c2206c1a06418084200781f0741c0ec3a0e438 ++
      wordBlock 10 60 0x58d555595454d595695855d625856057d525454f5415e5755c56d07421054190a424e2338cd32ccc318c5320c7328c9378dd370db368d9380df384c430cd835cd6354d434cd2344d033cc2 ++
      wordBlock 10 60 0x8f63c8ea3b9424f93a4d92e4c9464a926348d6378da388e59c66d9f6819d679926459063d9865d9a6659464d966556e5b5705bd7a5e5785dd765d56a5a56859d6b5b1725c5745cd6659564 ++
      wordBlock 10 60 0x9e286a1689a2a87a2284a0e82a06809d2739d6769ae6c9c26f9ca719a26a9a6679b66e922479164691243906428fa408fe6098a6197e669966498e5d97a5a9665895e5696e5c9565494e52 ++
      wordBlock 10 60 0xc9323c8b21b46d0b3acfb36ccb2acbb26e7b9ae5b92e3b8ae1b82dfb1ac5b22c7b7addb6edcb6ad9b5ed8b5ac2b06c4b0ed5b52d3b4a7b9ea7d9f27f9fa79a4a90a468fa4e8ba328ea3677 ++
      wordBlock 10 33 0x33ccef45d1338cdf3ace741d033fcfb43d0b3dcd736cc730cbf2ecb734cb32bcab29ccf32c9b25ca327).toArray

theorem row1314_length : List.length BetaIrreducible4Expanded.m1314.bad = 1113 := by decide +kernel

theorem row1314_window0 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 0 100 = true := by decide +kernel

theorem row1314_window1 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 100 100 = true := by decide +kernel

theorem row1314_window2 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 200 87 = true := by decide +kernel

theorem row1314_window3 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 287 70 = true := by decide +kernel

theorem row1314_window4 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 357 59 = true := by decide +kernel

theorem row1314_window5 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 416 53 = true := by decide +kernel

theorem row1314_window6 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 469 48 = true := by decide +kernel

theorem row1314_window7 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 517 44 = true := by decide +kernel

theorem row1314_window8 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 561 41 = true := by decide +kernel

theorem row1314_window9 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 602 39 = true := by decide +kernel

theorem row1314_window10 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 641 36 = true := by decide +kernel

theorem row1314_window11 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 677 35 = true := by decide +kernel

theorem row1314_window12 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 712 33 = true := by decide +kernel

theorem row1314_window13 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 745 32 = true := by decide +kernel

theorem row1314_window14 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 777 30 = true := by decide +kernel

theorem row1314_window15 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 807 29 = true := by decide +kernel

theorem row1314_window16 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 836 28 = true := by decide +kernel

theorem row1314_window17 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 864 28 = true := by decide +kernel

theorem row1314_window18 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 892 27 = true := by decide +kernel

theorem row1314_window19 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 919 26 = true := by decide +kernel

theorem row1314_window20 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 945 25 = true := by decide +kernel

theorem row1314_window21 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 970 25 = true := by decide +kernel

theorem row1314_window22 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 995 24 = true := by decide +kernel

theorem row1314_window23 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 1019 23 = true := by decide +kernel

theorem row1314_window24 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 1042 23 = true := by decide +kernel

theorem row1314_window25 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 1065 22 = true := by decide +kernel

theorem row1314_window26 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 1087 22 = true := by decide +kernel

theorem row1314_window27 : Scalars.locatedWindow BetaIrreducible4Expanded.m1314.bad beta1betaModes.m1314.bad row1314_addresses 1109 4 = true := by decide +kernel

theorem row1314 : Scalars.Receipt GateBits.models[3]! 1314 beta1betaModes.m1314.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible4Modes.m1314) (expanded := BetaIrreducible4Expanded.m1314.bad)
    (ids := BetaPrefixes.p33) (addresses := row1314_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible4Book.complete1314
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1314_window0 row1314_window1) row1314_window2) row1314_window3) row1314_window4) row1314_window5) row1314_window6) row1314_window7) row1314_window8) row1314_window9) row1314_window10) row1314_window11) row1314_window12) row1314_window13) row1314_window14) row1314_window15) row1314_window16) row1314_window17) row1314_window18) row1314_window19) row1314_window20) row1314_window21) row1314_window22) row1314_window23) row1314_window24) row1314_window25) row1314_window26) row1314_window27); rw [row1314_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts21
