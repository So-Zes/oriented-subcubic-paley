module

public import Draft.Core.GateRowsData.BetaIrreducible0Book
public import Draft.Core.GateRowsData.BetaIrreducible0Expanded
public import Draft.Core.GateRowsData.BetaIrreducible17Book
public import Draft.Core.GateRowsData.BetaIrreducible17Expanded
public import Draft.Core.GateRowsData.BetaIrreducible18Book
public import Draft.Core.GateRowsData.BetaIrreducible18Expanded
public import Draft.Core.GateRowsData.BetaIrreducible1Book
public import Draft.Core.GateRowsData.BetaIrreducible1Expanded
public import Draft.Core.GateRowsData.BetaIrreducible20Book
public import Draft.Core.GateRowsData.BetaIrreducible20Expanded
public import Draft.Core.GateRowsData.BetaIrreducible24Book
public import Draft.Core.GateRowsData.BetaIrreducible24Expanded
public import Draft.Core.GateRowsData.BetaIrreducible2Book
public import Draft.Core.GateRowsData.BetaIrreducible2Expanded
public import Draft.Core.GateRowsData.BetaIrreducible6Book
public import Draft.Core.GateRowsData.BetaIrreducible6Expanded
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

namespace Seven.GateSheet.BetaScalarReceipts30

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1836_addresses : Array Nat := (wordBlock 10 60 0xec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x43d0e4350c42cc7318c5310c3308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b89e2749c26c9a2649825c962549424c92244901785d1705b1685916057158551505314851 ++
      wordBlock 10 60 0x56959561575595555153549515414f5394d5314b529495214751945511344cd324c5304bd2e4b52c4ad2a4a52849d264952448d224852047d1e4751c46d1a4651845d164551444d1244510 ++
      wordBlock 10 60 0x701b03801789e1781df779dd771db769d9761d7759d5751d3749c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d5b ++
      wordBlock 10 60 0x21883210821184e1344c1284912c4811c4410c42104400f83f1404f1143c0f41a064170581404810054130440f0600b028020340c020060100901c0500c0009023098250841f074220801e ++
      wordBlock 10 60 0x48d254811845d194410f43902400fe40d013fcfd415043f0fb3e8f93dcf83d0f63d4f33c50642909421073c8a92a0a72b4ac2acaa298a5290a3284a02889f2308523c8e2348b2288922087 ++
      wordBlock 10 60 0x66da067d99661876218960d9a65d946559664d926418e6319163d8d62d8a615866114250d3d4f93c4ed3a5053f501384dd394d9354791f46d1d4711a459124551444d1142d0d4312448921 ++
      wordBlock 10 60 0x44140401303c180000e81a0581e158521184e1283e108360b8260e8320a821d0721c1745cf739cb735cc729c9715c471dc6709c36adaa6b9af6b1ad6a1a5689a16a5a7699a468d9e6759c ++
      wordBlock 10 60 0x1e0751d0771d87d1f07b1a86d1b86c1a46819c661ac731c8711946418c621c06f1846017c0b0280d03006024050200401c03008260941b0902307c2207821074200700105c160681904815 ++
      wordBlock 10 60 0x43d1f4751c46d1e4690d4310b46117464dc37cdb378da374d938ce2360e1380f03bcee3b4ec3a8eb35ce7398e53a4e8390c8358d5350d3348d133cd032cca330cd338c91e8812007f1f879 ++
      wordBlock 10 60 0x6999c66da067d9e6757a5ed82601815e57f5b1785d1755dd765c1735bd725b9715b56b5f57e5f16859d655996458d625856a5a55f579605755c4491644d1545111491254892148d2043910 ++
      wordBlock 10 48 0x7d5f47da0480df980a017e1f77f6007f1ff7edfe7e9eb7cdea7c9e87a5e6795e7791e37bdee7c5f07b1ed6b1ad6a9ab6bdae695a9691a36a1a2685a7).toArray

theorem row1836_length : List.length BetaIrreducible1Expanded.m1836.bad = 708 := by decide +kernel

theorem row1836_window0 : Scalars.locatedWindow BetaIrreducible1Expanded.m1836.bad beta1betaModes.m1836.bad row1836_addresses 0 100 = true := by decide +kernel

theorem row1836_window1 : Scalars.locatedWindow BetaIrreducible1Expanded.m1836.bad beta1betaModes.m1836.bad row1836_addresses 100 100 = true := by decide +kernel

theorem row1836_window2 : Scalars.locatedWindow BetaIrreducible1Expanded.m1836.bad beta1betaModes.m1836.bad row1836_addresses 200 87 = true := by decide +kernel

theorem row1836_window3 : Scalars.locatedWindow BetaIrreducible1Expanded.m1836.bad beta1betaModes.m1836.bad row1836_addresses 287 70 = true := by decide +kernel

theorem row1836_window4 : Scalars.locatedWindow BetaIrreducible1Expanded.m1836.bad beta1betaModes.m1836.bad row1836_addresses 357 59 = true := by decide +kernel

theorem row1836_window5 : Scalars.locatedWindow BetaIrreducible1Expanded.m1836.bad beta1betaModes.m1836.bad row1836_addresses 416 53 = true := by decide +kernel

theorem row1836_window6 : Scalars.locatedWindow BetaIrreducible1Expanded.m1836.bad beta1betaModes.m1836.bad row1836_addresses 469 48 = true := by decide +kernel

theorem row1836_window7 : Scalars.locatedWindow BetaIrreducible1Expanded.m1836.bad beta1betaModes.m1836.bad row1836_addresses 517 44 = true := by decide +kernel

theorem row1836_window8 : Scalars.locatedWindow BetaIrreducible1Expanded.m1836.bad beta1betaModes.m1836.bad row1836_addresses 561 41 = true := by decide +kernel

theorem row1836_window9 : Scalars.locatedWindow BetaIrreducible1Expanded.m1836.bad beta1betaModes.m1836.bad row1836_addresses 602 39 = true := by decide +kernel

theorem row1836_window10 : Scalars.locatedWindow BetaIrreducible1Expanded.m1836.bad beta1betaModes.m1836.bad row1836_addresses 641 36 = true := by decide +kernel

theorem row1836_window11 : Scalars.locatedWindow BetaIrreducible1Expanded.m1836.bad beta1betaModes.m1836.bad row1836_addresses 677 31 = true := by decide +kernel

theorem row1836 : Scalars.Receipt GateBits.models[3]! 1836 beta1betaModes.m1836.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible1Modes.m1836) (expanded := BetaIrreducible1Expanded.m1836.bad)
    (ids := BetaPrefixes.p33) (addresses := row1836_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible1Book.complete1836
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1836_window0 row1836_window1) row1836_window2) row1836_window3) row1836_window4) row1836_window5) row1836_window6) row1836_window7) row1836_window8) row1836_window9) row1836_window10) row1836_window11); rw [row1836_length]; exact h))

theorem row1864 : Scalars.Receipt GateBits.models[3]! 1864 beta1betaModes.m1864.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible17Modes.m1864) (expanded := BetaIrreducible17Expanded.m1864.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 60 0x657615580081efac70bee9e6964a688a386040f38d30a2c1002cf2b6caeaa689e69645134912481c61440c2040 ++
      wordBlock 6 18 0xe78df6d35964a689e671d7de6da).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible17Book.complete1864
    (by decide +kernel) (by decide +kernel)

theorem row1866 : Scalars.Receipt GateBits.models[3]! 1866 beta1betaModes.m1866.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible6Modes.m1866) (expanded := BetaIrreducible6Expanded.m1866.bad)
    (ids := BetaPrefixes.p33) (addresses := ([]).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible6Book.complete1866
    (by decide +kernel) (by decide +kernel)

def row1872_addresses : Array Nat := (wordBlock 11 60 0x760e81c83806e0d81a8340660c81883005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800 ++
      wordBlock 11 60 0x11c2344608b1142244408710c214420831042044007f0fc1f43e07b0f41e43c0770ec1d43a0730e41c43806f0dc1b43606b0d41a4340670cc1943204c0961282484808e118228440861082084007e0f81e83c ++
      wordBlock 11 60 0x2b6568ac9582ae558aa9542a6548a895029e538a694c296528a49482664c89893025e4b89692c2564a89492824e498929242464889092023e4788e91c2364688c91822e4588a91412c2544a0931242444808f ++
      wordBlock 11 60 0x45e8b916a2c4568a914a2844e89912a24446888c498830e618c2984306608c09802fe5f8be97c2f65e8bc9782ee5d8ba9742e65c8b89702de5b8b696c2d65a8b49682ce598b29642c6588b09602be578ae95c ++
      wordBlock 11 60 0x52ca554a293524a454828f51ca354628b514a254428750ca15422584ae9592aa544a694928a5049e93926a4c49692924a4848e91922a4448690920a4047e8f91ea3c4768e91ca3846e8d91aa344668c918a30 ++
      wordBlock 11 60 0x66acd199b32662cc197b2e65acb195b2a652ca193b2664ac9191b22642c818fb1e63ac718db1a632c618bb1662ac5189b12622c4187b0e61ac3185b0a612c2183b0660ac1181a9f53ca754e29b534a654c297 ++
      wordBlock 11 60 0x1402c0400900ceb9d6bac756ea9d4ba874ee99d2ba4746e89d0ba073ed71adb5a6b2d61abb566aad51a9b526a2d41a7b4e69ad31a5b4a692d21a3b4668ad11a1b42682d019fb3e67acf19db3a672ce19bb36 ++
      wordBlock 11 60 0xb4160278500a2148298540aa134270330640bc1702b0540d41a0300620b01681b0340800f82103c0700e80e01e03406012026044080010040140180400008c1102905009c128260480580a81903005c0a007 ++
      wordBlock 11 60 0x1fc4408710c22243c8690b214408819012004208490720c414820fc1fa3ec7d0f81ee3c0720e21c6384730e51d039c7c8f61ea3c87a0f31e23b8760ea1de3b4758e90bc17c300610c418c2b8560ba1702c85b ++
      wordBlock 11 60 0x4007f4ff9fe3f87a8f49eb3d07b8f69ef3d87d8fb9f53e87c8f99f13e0788f19e03c2518a2947288508a09432804dc9b1352684ec9d1392704f49e13f27c4688d9182324508a91622e4748e11f23c44c890ff ++
      wordBlock 11 60 0x4ca9992ea5c4b496d2ca274528a1132244468951122d4588ad152214408710ea1a43685d0b21542887d0f21943084d092114208390620f41a8290420b4127ecfd1f93f079cf31e53c88150220740c80501a02 ++
      wordBlock 11 60 0x604bf57d2f95ecbd57dafc5eebe178af25debb976af05d8bad7a2f35d4ba5742e7502a013f27f4ec9d53a2734f89e93c27d4f69e53ba825069c13726c4d49bd36a6b4d298d30a644c49812fa5e4e49c533a68 ++
      wordBlock 11 60 0x6e4dd1b9b71718e2dc5389700dfdbf37d6ceda1b2b666c6d91b13616bed81af35d6dedc1b6b6e6d6db1b4b6a620c458930f618c358730b610c2585307608c1583303634c658c31762cc558a313600c057fafe ++
      wordBlock 11 60 0x20080280002e0540b01803205207c1081b03a05c0c81502603c0880d01602403805005cd399728e4dc9391720e3dceb9e736e71cc39772ce55c738d710e1dc2b86708e0dc0b826f6df1bcb7a6ecde1bbb75 ++
      wordBlock 11 60 0x144284500a614a29c5209f13c2744e09b12e2604d09905e0b81a8340580b4198320540ac188300220400780d01c0300981204a09c1302404408c148280120200380b0140180e01d0360681002103e07801804 ++
      wordBlock 11 60 0x23446c6b0d51a834c678d219c344668d019832c6e0de1ba36c6c0da1b235c700df19031c650c91782f4630ba1762e45c0b716c2d45a0c515e2b8590b11662c0608c418030c5f8c217c2a8558a81522b4560a3 ++
      wordBlock 11 60 0x346688d49a834c69cd69ac3546acde1bb37a6e8e01bf3826f8e19c5388708e39c9390718cf19f340684cc197332658ce19b33a668c819131e638ca195326648c698c3166288a91422e4588f11f2384748c119 ++
      wordBlock 11 60 0x554ad55a2a854ea9952aa0546a91512a144a89111a224588ad16a2a44e8a5142263b0764ee1dd3bc77cea9d43ae758e91d33b476ce79ce3a2740da1b336a6c8dc1b73726d8e59ca39a730d79ae3626c0d29a4 ++
      wordBlock 11 60 0x616b79702df5bab8970ae65cab716dada5b2b8d722d059eb616bad55acb5169ad25a2b3966acc596b2163aca592af55e2c658ab05622c0586afd612be576ae9562b0566abd592ae562ab55c2b7572ad954aab ++
      wordBlock 11 60 0x7b8f35e63ce796f25e43ca78ef65ed3d77b0f19e2bc4786ec5d93af760f01e13c177eef1df3bd776ee1dcbb7774ed1dabb376cc2984b0860ec1982b04606c618cb1a62ec518ab16626c4188b1261ec3186b0e ++
      wordBlock 11 45 0x3fc7f6fe9fcbf57f0fddfb3f17e8fcdf94007feff9febe87cefc1f7bee7daf99f2beb7d8fa5f53e37c8f85f13e07bef51eb3d37aaf41e93cf7a2f75ef3db).toArray

theorem row1872_length : List.length BetaIrreducible2Expanded.m1872.bad = 1245 := by decide +kernel

theorem row1872_window0 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 0 100 = true := by decide +kernel

theorem row1872_window1 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 100 100 = true := by decide +kernel

theorem row1872_window2 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 200 87 = true := by decide +kernel

theorem row1872_window3 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 287 70 = true := by decide +kernel

theorem row1872_window4 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 357 59 = true := by decide +kernel

theorem row1872_window5 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 416 53 = true := by decide +kernel

theorem row1872_window6 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 469 48 = true := by decide +kernel

theorem row1872_window7 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 517 44 = true := by decide +kernel

theorem row1872_window8 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 561 41 = true := by decide +kernel

theorem row1872_window9 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 602 39 = true := by decide +kernel

theorem row1872_window10 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 641 36 = true := by decide +kernel

theorem row1872_window11 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 677 35 = true := by decide +kernel

theorem row1872_window12 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 712 33 = true := by decide +kernel

theorem row1872_window13 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 745 32 = true := by decide +kernel

theorem row1872_window14 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 777 30 = true := by decide +kernel

theorem row1872_window15 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 807 29 = true := by decide +kernel

theorem row1872_window16 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 836 28 = true := by decide +kernel

theorem row1872_window17 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 864 28 = true := by decide +kernel

theorem row1872_window18 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 892 27 = true := by decide +kernel

theorem row1872_window19 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 919 26 = true := by decide +kernel

theorem row1872_window20 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 945 25 = true := by decide +kernel

theorem row1872_window21 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 970 25 = true := by decide +kernel

theorem row1872_window22 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 995 24 = true := by decide +kernel

theorem row1872_window23 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 1019 23 = true := by decide +kernel

theorem row1872_window24 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 1042 23 = true := by decide +kernel

theorem row1872_window25 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 1065 22 = true := by decide +kernel

theorem row1872_window26 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 1087 22 = true := by decide +kernel

theorem row1872_window27 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 1109 22 = true := by decide +kernel

theorem row1872_window28 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 1131 21 = true := by decide +kernel

theorem row1872_window29 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 1152 21 = true := by decide +kernel

theorem row1872_window30 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 1173 20 = true := by decide +kernel

theorem row1872_window31 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 1193 20 = true := by decide +kernel

theorem row1872_window32 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 1213 20 = true := by decide +kernel

theorem row1872_window33 : Scalars.locatedWindow BetaIrreducible2Expanded.m1872.bad beta1betaModes.m1872.bad row1872_addresses 1233 12 = true := by decide +kernel

theorem row1872 : Scalars.Receipt GateBits.models[3]! 1872 beta1betaModes.m1872.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible2Modes.m1872) (expanded := BetaIrreducible2Expanded.m1872.bad)
    (ids := BetaPrefixes.p33) (addresses := row1872_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible2Book.complete1872
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1872_window0 row1872_window1) row1872_window2) row1872_window3) row1872_window4) row1872_window5) row1872_window6) row1872_window7) row1872_window8) row1872_window9) row1872_window10) row1872_window11) row1872_window12) row1872_window13) row1872_window14) row1872_window15) row1872_window16) row1872_window17) row1872_window18) row1872_window19) row1872_window20) row1872_window21) row1872_window22) row1872_window23) row1872_window24) row1872_window25) row1872_window26) row1872_window27) row1872_window28) row1872_window29) row1872_window30) row1872_window31) row1872_window32) row1872_window33); rw [row1872_length]; exact h))

def row1890_addresses : Array Nat := (wordBlock 10 60 0xec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x42d0a4250835cd6354d434cd2344d033cce334cc32cca324c831cc6314c42ecba2e4b82dcb62d4b41ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c520f43c ++
      wordBlock 10 60 0x5856057d5e5755c56d5a5655855d565555454d525455053d4e5354c52d4a525484b52c4ad2a4a52849d264952448d224852047d1e4751c46d1a4651845d164551444d124451043d0e4350c ++
      wordBlock 10 60 0x6c1a0741c05c190601603c110400e0501504813000010100500c027bdee7b5ec765d875dd6755d474dd2745d073dce735cc72dca725c871dc6715c470dc2705c06fdbe6f5bc5956458d62 ++
      wordBlock 10 60 0x298a72689b2749c27c9e2b0ad2b8af2a4a828ca2294a4284a0140511384f11045118471304d1284b124480f83f108431044008823094240802107c1e098270a029018070200902c0d0300a ++
      wordBlock 10 60 0x4c53050d424e93b4e1394cd324d5344bd2e43d0e44d124451042d0a425084350c41d064150440d02405003d4f73d8f43fcfe3e4fb3e8f83f4fc304c02f0bd308c32fcbe2c8b32c0b12acaa ++
      wordBlock 10 60 0x76dda779dd77ddc715c4705c06f5bc71dc670dc26fdbe6e5b86edba6ddb66d5b46b5ac6adaa6a5a86c5b06bdae6cdb268da2685a067d9e699a569da451d46515445053e4f5404fd3c4dd36 ++
      wordBlock 10 60 0x1d0750781f0802109c260a0290902508c2204c12054140400f0440e02009018070300b0340a06017064160681b0701d0080300400010058260881e067a5e87adea79de6791e3795e2785e0 ++
      wordBlock 10 60 0x380e13b0eb3b4ea3b8ef370dd368db378df360d925c96264982208925494218872148420c822489324490200812388d2308f22c8a1fc7e1f47c1ec7a1e4781d8771b46c1b86f1c8731c470 ++
      wordBlock 10 60 0x605806258861d8661583611825fd7e5f57c5c5735c9705bd6e5ed7a5b56c5e5785ad6a5a5685d5745dd7659d664451043d0e44d12425084350c42d0a3c8f33c0f1398e939ce8390e3394e2 ++
      wordBlock 10 54 0x8160480e027fdfe806007e5f87f5fb7f1fa7ddf67d5f47cdf17c9f0705c071dc66fdbe715c46f5bc70dc266d9a6659865d966759c6559464d9262d8a6358c6459063d8e).toArray

theorem row1890_length : List.length BetaIrreducible0Expanded.m1890.bad = 654 := by decide +kernel

theorem row1890_window0 : Scalars.locatedWindow BetaIrreducible0Expanded.m1890.bad beta1betaModes.m1890.bad row1890_addresses 0 100 = true := by decide +kernel

theorem row1890_window1 : Scalars.locatedWindow BetaIrreducible0Expanded.m1890.bad beta1betaModes.m1890.bad row1890_addresses 100 100 = true := by decide +kernel

theorem row1890_window2 : Scalars.locatedWindow BetaIrreducible0Expanded.m1890.bad beta1betaModes.m1890.bad row1890_addresses 200 87 = true := by decide +kernel

theorem row1890_window3 : Scalars.locatedWindow BetaIrreducible0Expanded.m1890.bad beta1betaModes.m1890.bad row1890_addresses 287 70 = true := by decide +kernel

theorem row1890_window4 : Scalars.locatedWindow BetaIrreducible0Expanded.m1890.bad beta1betaModes.m1890.bad row1890_addresses 357 59 = true := by decide +kernel

theorem row1890_window5 : Scalars.locatedWindow BetaIrreducible0Expanded.m1890.bad beta1betaModes.m1890.bad row1890_addresses 416 53 = true := by decide +kernel

theorem row1890_window6 : Scalars.locatedWindow BetaIrreducible0Expanded.m1890.bad beta1betaModes.m1890.bad row1890_addresses 469 48 = true := by decide +kernel

theorem row1890_window7 : Scalars.locatedWindow BetaIrreducible0Expanded.m1890.bad beta1betaModes.m1890.bad row1890_addresses 517 44 = true := by decide +kernel

theorem row1890_window8 : Scalars.locatedWindow BetaIrreducible0Expanded.m1890.bad beta1betaModes.m1890.bad row1890_addresses 561 41 = true := by decide +kernel

theorem row1890_window9 : Scalars.locatedWindow BetaIrreducible0Expanded.m1890.bad beta1betaModes.m1890.bad row1890_addresses 602 39 = true := by decide +kernel

theorem row1890_window10 : Scalars.locatedWindow BetaIrreducible0Expanded.m1890.bad beta1betaModes.m1890.bad row1890_addresses 641 13 = true := by decide +kernel

theorem row1890 : Scalars.Receipt GateBits.models[3]! 1890 beta1betaModes.m1890.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible0Modes.m1890) (expanded := BetaIrreducible0Expanded.m1890.bad)
    (ids := BetaPrefixes.p33) (addresses := row1890_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible0Book.complete1890
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1890_window0 row1890_window1) row1890_window2) row1890_window3) row1890_window4) row1890_window5) row1890_window6) row1890_window7) row1890_window8) row1890_window9) row1890_window10); rw [row1890_length]; exact h))

theorem row1948 : Scalars.Receipt GateBits.models[3]! 1948 beta1betaModes.m1948.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible24Modes.m1948) (expanded := BetaIrreducible24Expanded.m1948.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 5 36 0xe6f52a4dee6356aee2f39523039486cdab49c92818820).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible24Book.complete1948
    (by decide +kernel) (by decide +kernel)

def row1954_addresses : Array Nat := (wordBlock 8 60 0x54c4b4a494847464544434241403f3e3d3c3b3a39383736353433323130232221201f1e1d1c1b1a19181716151413120b0a09080706050403020100 ++
      wordBlock 8 60 0x30292918b8a898883828f908e8d8c8786858481807d7a78777f7e7c7b79762e2c2f2d2b2a29272824262515141312171611100f0706080203010004 ++
      wordBlock 8 57 0x6d6c747572736b6a6869676665716e706f64635e625d5c61605a5b5f595756585554535052514d4f4e1312171615140e0d0c06080700010405).toArray

theorem row1954_length : List.length BetaIrreducible20Expanded.m1954.bad = 177 := by decide +kernel

theorem row1954_window0 : Scalars.locatedWindow BetaIrreducible20Expanded.m1954.bad beta1betaModes.m1954.bad row1954_addresses 0 100 = true := by decide +kernel

theorem row1954_window1 : Scalars.locatedWindow BetaIrreducible20Expanded.m1954.bad beta1betaModes.m1954.bad row1954_addresses 100 77 = true := by decide +kernel

theorem row1954 : Scalars.Receipt GateBits.models[3]! 1954 beta1betaModes.m1954.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible20Modes.m1954) (expanded := BetaIrreducible20Expanded.m1954.bad)
    (ids := BetaPrefixes.p33) (addresses := row1954_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible20Book.complete1954
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row1954_window0 row1954_window1); rw [row1954_length]; exact h))

def row1956_addresses : Array Nat := (wordBlock 8 60 0x4f4e4d4c4b4a494847464544434241403f3837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161506050403020100 ++
      wordBlock 8 60 0x3e3c3a3b392d2a2c2b292825272624322f31302e1817191615222123201f1d1c1e1b1a140f0e131211109f9e9d9c9b9a995a59585756555453525150 ++
      wordBlock 8 60 0x2c291c1e1d1b1a1719181615212322201f0d0a0908070c0bacadabaaa9a8a7989796958d93949291908f8e8c8b887f807e7d8a89878685848382813d ++
      wordBlock 8 54 0xa3a4a2a1a6a5a07978777675737471727c7b7a706f68666765646e6d6362616b6c6a69605f5e5c5b5d282625272432302f312e2d2b2a).toArray

theorem row1956_length : List.length BetaIrreducible9Expanded.m1956.bad = 234 := by decide +kernel

theorem row1956_window0 : Scalars.locatedWindow BetaIrreducible9Expanded.m1956.bad beta1betaModes.m1956.bad row1956_addresses 0 100 = true := by decide +kernel

theorem row1956_window1 : Scalars.locatedWindow BetaIrreducible9Expanded.m1956.bad beta1betaModes.m1956.bad row1956_addresses 100 100 = true := by decide +kernel

theorem row1956_window2 : Scalars.locatedWindow BetaIrreducible9Expanded.m1956.bad beta1betaModes.m1956.bad row1956_addresses 200 34 = true := by decide +kernel

theorem row1956 : Scalars.Receipt GateBits.models[3]! 1956 beta1betaModes.m1956.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible9Modes.m1956) (expanded := BetaIrreducible9Expanded.m1956.bad)
    (ids := BetaPrefixes.p33) (addresses := row1956_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible9Book.complete1956
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1956_window0 row1956_window1) row1956_window2); rw [row1956_length]; exact h))

theorem row1972 : Scalars.Receipt GateBits.models[3]! 1972 beta1betaModes.m1972.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible18Modes.m1972) (expanded := BetaIrreducible18Expanded.m1972.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 7 60 0x9b323457d1e243850603f7aedd3c2c5ca98282c60914386870a124c84c95223448501f3c74e1b3464992224078e1a3058a1218080 ++
      wordBlock 7 30 0x25ca6cd5cb868cd93062bdbad58b94a856a938a123470b1820182).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible18Book.complete1972
    (by decide +kernel) (by decide +kernel)

theorem row2026 : Scalars.Receipt GateBits.models[3]! 2026 beta1betaModes.m2026.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible17Modes.m2026) (expanded := BetaIrreducible17Expanded.m2026.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 60 0x5544914d03ced74cf29a779d7dc6996d88a18e05d62c92881c6aeaa689648e28607de75c6da65834c1440c2040 ++
      wordBlock 6 18 0xbafc31b2d65b6988638a075f79c).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible17Book.complete2026
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.BetaScalarReceipts30
