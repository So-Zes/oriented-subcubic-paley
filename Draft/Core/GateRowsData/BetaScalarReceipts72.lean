module

public import Draft.Core.GateRowsData.BetaIrreducible0Book
public import Draft.Core.GateRowsData.BetaIrreducible0Expanded
public import Draft.Core.GateRowsData.BetaIrreducible17Book
public import Draft.Core.GateRowsData.BetaIrreducible17Expanded
public import Draft.Core.GateRowsData.BetaIrreducible18Book
public import Draft.Core.GateRowsData.BetaIrreducible18Expanded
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

namespace Seven.GateSheet.BetaScalarReceipts72

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3808_addresses : Array Nat := (wordBlock 10 60 0xec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x1dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c ++
      wordBlock 10 60 0x370db368d9360d7358d5350d3348d1340cf338cd330cb328c9320c7318c5310c3308c1300bf2f89424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e478 ++
      wordBlock 10 60 0x695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f4ef3b8ed3b0eb3a8e93a0e7398e5390e3388e1380df378dd ++
      wordBlock 10 60 0x89e268962488e22885da765d875dd6755d474dd2745d073dce735cc72dca725c871dc6715c470dc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6 ++
      wordBlock 10 60 0xbf6fcbeefabe6f8bdef6bd6f4bcef2bc6f0bbeeebb6ecbaeeaba6e8b9ee6b964a9264891e469164490e42906408fe3e8f63c8ee3a8e6388de368d6348ce328c6308be2e8b62c8ae2a8a628 ++
      wordBlock 10 60 0xe1784e0f82e0780dff7edf77cdef7ade778ddf76dd768d9f66d9764d8f62d8760d7f5ed775cd6f5ad6758d5f56d5754d4f52d4724c8f22c8720c7f1ec771cc6f1ac6704c0f02c0700bfefe ++
      wordBlock 10 60 0x98481244c1344b128401043a0ec3e0fc3d0f0320cc2c0b4300c42f0b81e07c2208c2108017058190600c0340e03c0000405010030081c0741a06c11040140541204c0601c0b0280902386 ++
      wordBlock 10 60 0x25c98264a12809f2789a26c952586118064194631885915c581585b1684e13c511406b1a86819c691985c1745f178541545214c4210c4611c45110340d4380e4370d82b0a824094280a427 ++
      wordBlock 10 60 0x591635795d5a96959965589615815f5715b5695954d5254550555565514b5615753d4e5314d2e4b82ecba2d0b52dcb62f4bc2c0b12b0ad290a52c8b32b8af2a0a92acaa298a7288a32749c ++
      wordBlock 10 60 0x791e376ddc779dd7b5ee7bdf0799e579de8781df6418f6398d621876298961183649916519362d8c615866017f5f97d609815d5745cd725c5705b16b5e9795f17b5e1775d96e5bd6d5a167 ++
      wordBlock 10 60 0xb12c3afac0afebd8821f87a1d8621685e1586a1984a118721b84e148320b8260a80a017fe007e9f97e1f77d5f68420f8360e81e0881a0580e047f9fd7edfc7d1f37c5f27a9e97b1eb789e1 ++
      wordBlock 10 60 0xc4f14c370ec4712c430fc2f0cc1b05ba2e7b9ae5bbef0bb6eebaeecba6eab82dfb8ae1b7addb6ad9b92e3b72dbb5ad5b3acdb2ac9b62d7b4ed4b4ad1b42cfb32cbb22c7b0ac1af2bbb1ac5 ++
      wordBlock 10 60 0xedbb5ed3b3ecbb1ebfb0ebbadeafaceaba9e9ba5dc36fdbb6ddb36bdcf74dc772dab69d6357d735bd6b59d5353d4b51d5b55d2b49d434fd3b4dd334bd1b45d2347c1f08c270ac6317c5b15 ++
      wordBlock 10 60 0x1104510c42118470a82b09827094240a029104400f03d0ec3a0f83f0802107c1e088230380f0300d06c1a0741c020090180702c0a058170601900c02004000100504c120441005015e9fa8 ++
      wordBlock 10 60 0x3ecfa3dcf63e4f83c4f03d4f416c5a15c59160561a06919c661ac6a14c5215055184601946319062140511384f1745c1785f0d8370d4340e0391284b124481304d0c8330b82f0b42c0c031 ++
      wordBlock 10 60 0x4dd2e4b5364d52c4ad344cd324c52a4a51d4712749925491234892846d1a4651f4851e4811845d16455124451043d1444d0440d0e435024050c42d003fd0841d0942906414fe3f4f33c8fc ++
      wordBlock 10 60 0x97e5194a4f9425996a5b9724c92e4d93a579618861d8a6259464d92645856198e6359063d836118c62d7e5f582605805fd404fd425053e4f53c4ed4751949521455114a4e53a50d304bd38 ++
      wordBlock 10 60 0xa6694a4e91a4a86a1688a1e8da3a8ca2e90a3e83a1281a0a89a2a739d2719ca7fa027d9fa6f9c26d9ba6b9b27b9f2799ea699aa679a26599a779e2759da639926198a5595a539525e97660 ++
      wordBlock 10 60 0xcaf38cdf36cd734ccf32cc726c96ebbb2e9baae7ba2e5b9af0bbeeebb6baae6b8adeb6ad6b0abeb4aceb2ac6a8a9eaeab6a6a96acaaea2a86a4a8ea0a7eaaaa69ea7698a5e96a569ca6e9a ++
      wordBlock 10 60 0xe5f9ae679ee779be7396e57a1e8ba4e8f94e4f92e478fe438de3b8be3389e2b88e1f5ad6758d5f5cd6f52d4756d5754d4f40cff3ecf744d0f42d073ace73ccef30cbf2ecb728c9f2aca72c ++
      wordBlock 10 3 0x39fe8398).toArray

theorem row3808_length : List.length BetaIrreducible17Expanded.m3808.bad = 1263 := by decide +kernel

theorem row3808_window0 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 0 100 = true := by decide +kernel

theorem row3808_window1 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 100 100 = true := by decide +kernel

theorem row3808_window2 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 200 87 = true := by decide +kernel

theorem row3808_window3 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 287 70 = true := by decide +kernel

theorem row3808_window4 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 357 59 = true := by decide +kernel

theorem row3808_window5 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 416 53 = true := by decide +kernel

theorem row3808_window6 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 469 48 = true := by decide +kernel

theorem row3808_window7 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 517 44 = true := by decide +kernel

theorem row3808_window8 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 561 41 = true := by decide +kernel

theorem row3808_window9 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 602 39 = true := by decide +kernel

theorem row3808_window10 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 641 36 = true := by decide +kernel

theorem row3808_window11 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 677 35 = true := by decide +kernel

theorem row3808_window12 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 712 33 = true := by decide +kernel

theorem row3808_window13 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 745 32 = true := by decide +kernel

theorem row3808_window14 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 777 30 = true := by decide +kernel

theorem row3808_window15 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 807 29 = true := by decide +kernel

theorem row3808_window16 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 836 28 = true := by decide +kernel

theorem row3808_window17 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 864 28 = true := by decide +kernel

theorem row3808_window18 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 892 27 = true := by decide +kernel

theorem row3808_window19 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 919 26 = true := by decide +kernel

theorem row3808_window20 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 945 25 = true := by decide +kernel

theorem row3808_window21 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 970 25 = true := by decide +kernel

theorem row3808_window22 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 995 24 = true := by decide +kernel

theorem row3808_window23 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 1019 23 = true := by decide +kernel

theorem row3808_window24 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 1042 23 = true := by decide +kernel

theorem row3808_window25 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 1065 22 = true := by decide +kernel

theorem row3808_window26 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 1087 22 = true := by decide +kernel

theorem row3808_window27 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 1109 22 = true := by decide +kernel

theorem row3808_window28 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 1131 21 = true := by decide +kernel

theorem row3808_window29 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 1152 21 = true := by decide +kernel

theorem row3808_window30 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 1173 20 = true := by decide +kernel

theorem row3808_window31 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 1193 20 = true := by decide +kernel

theorem row3808_window32 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 1213 20 = true := by decide +kernel

theorem row3808_window33 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 1233 19 = true := by decide +kernel

theorem row3808_window34 : Scalars.locatedWindow BetaIrreducible17Expanded.m3808.bad beta1betaModes.m3808.bad row3808_addresses 1252 11 = true := by decide +kernel

theorem row3808 : Scalars.Receipt GateBits.models[3]! 3808 beta1betaModes.m3808.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible17Modes.m3808) (expanded := BetaIrreducible17Expanded.m3808.bad)
    (ids := BetaPrefixes.p33) (addresses := row3808_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible17Book.complete3808
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3808_window0 row3808_window1) row3808_window2) row3808_window3) row3808_window4) row3808_window5) row3808_window6) row3808_window7) row3808_window8) row3808_window9) row3808_window10) row3808_window11) row3808_window12) row3808_window13) row3808_window14) row3808_window15) row3808_window16) row3808_window17) row3808_window18) row3808_window19) row3808_window20) row3808_window21) row3808_window22) row3808_window23) row3808_window24) row3808_window25) row3808_window26) row3808_window27) row3808_window28) row3808_window29) row3808_window30) row3808_window31) row3808_window32) row3808_window33) row3808_window34); rw [row3808_length]; exact h))

theorem row3810 : Scalars.Receipt GateBits.models[3]! 3810 beta1betaModes.m3810.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible6Modes.m3810) (expanded := BetaIrreducible6Expanded.m3810.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 60 0x1144083df8db59648e799961759140718a2c8243080044170beeb628607de5544d234c2ca2481c61440c2040 ++
      wordBlock 6 21 0x34cf2c6bb2aa6871d69b3ce2091872ca).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible6Book.complete3810
    (by decide +kernel) (by decide +kernel)

def row3816_addresses : Array Nat := (wordBlock 11 60 0x760e81c83806e0d81a8340660c81883005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800 ++
      wordBlock 11 60 0xee1d83a8740e61c8388700de1b83686c0d61a8348680ce198328640c6188308600be1782e85c0b61682c8580ae1582a8540a61482885009e1382684c0961282484808e118228440861082084007e0f81e83c ++
      wordBlock 11 60 0x2a2540a794e29a530a594a1a6348688d019e338668cc196328648c818e318628c4186308608c017e2f85e8bc1762e85c8b816e2d85a8b41662c8588b015e2b856884106208408800fe1f83e87c0f61e83c878 ++
      wordBlock 11 60 0x31a630c598a312620c398630a610c1982302600bf97e2fa5f0bd97a2f25e0bb9762ea5d0b99722e25c0b796e2da5b0b596a2d25a0b39662ca590b19622c2580af95e2ba570ad95a2b2560ab9562aa550a9952 ++
      wordBlock 11 60 0x4ea9d139a724e29c137a6e4da9b135a6a4d29a133a664ca99131a624c27c4f81ef3dc7b4f61eb3d47a4f41e73cc794f21e33c4784f01df3bc774ee1db3b4764cd99a332660cb99632a650c9992322640c798e ++
      wordBlock 11 60 0x562ac157aae55aab155aaa552aa153aa654aa9151aa2542a814fa9e53aa714da9a532a614ba9652aa5149a92522a4147a8e51aa3145a8a512a2143a8650aa1141a82502a013fa7e4fa9f13da7a4f29e13ba76 ++
      wordBlock 11 60 0x71ae31c5b8a712e21c3b8670ae11c1b82702e01bfb7e6fadf1bdb7a6f2de1bbb766eadd1b9b726e2dc1b7b0760cc1582303604c05802ff5fcbf57e2fb5f4be57c2f75ecbd57a2f35e4bc55bab656aad159ab2 ++
      wordBlock 11 60 0x7b2f61ebbd67aaf51e9bd27a2f41e7bce79af31e5bca792f21e3bc678af11e1bc2782f01dfbbe77aef1ddbba772ee1dbbb676aed1d9bb2762ec1d7bae75aeb1d5baa752ea1d3b9672ae51c9b92722e41c7b8e ++
      wordBlock 11 60 0x4e0980d01902404c0b81802c0540a0390740f41f03c0760c41902b0540b01783005c0b4110230360700f8210400780e80c01a0400880f01c00c010000020240400a0160100280600ef81efbde7baf71edbda ++
      wordBlock 11 60 0x116294530a01442844f89e13a2704c09912c25c4488a10a218438880a013c2a0530a41442704d08c1142504909011c220430800fc2c0570b816c2d0590ac1542584c0821081983406e0e01b03504809414029 ++
      wordBlock 11 60 0x29c510a1942282514a3946292520a013d2784d09992c2564a89493f27c4dc9d13b2724e09b1352644c49812f25c4b49412724848c931251582ac540a71542a4518a413426c4608d12824c4a89211e2444808e ++
      wordBlock 11 60 0x3706d8db9ad3586acd51a8352720e39c538c6fce01be37a6f0dd1bb3686d4d99b23606c4d71af34e698d21a533a670d09a034468ccf19f2b4564ac1572a854cab1552b856caf15d296528a61502a2548a794d ++
      wordBlock 11 60 0x4de9b9322634c49853526b4d89a5332674d09952f25d4c097d2d2594a694927a4e4b896d2c2574ac9552a2514a09352624b494925241d63aa750e99d83ae738e69d23a2740e79cc396728e49c4386704e11b9 ++
      wordBlock 11 60 0x5d0b9d71ae45bab716cad85a6b496fade5b6b696aad75acb5168ad059eb39652cb584b0d62ac4582b015fabe57aaf15daba598b3564ac858eb195cab84ec9d53a2734fa9f93da7c4f29e93ba784e29c13926d ++
      wordBlock 11 60 0x708e0dc037f6f8dedc3385704e05bf37d6f0dddbb3756f4de5b93716e0dbdba3736dcdb5b4b686c2d81b1b626d4db1b5b676ccd95b235d6b8d7daf3596b0d6dad2e05c2b89782ef5dcbb575aec5cab9974aea ++
      wordBlock 11 60 0x8af1622b45589f14224c4a88b11a28c5289913a26c4b88f12221c448851061ec3e8730ea1e43b85f0c216c2e87f1021a43386d0d61c4378650c61642b744e85d039f73ce75ce39b74ae99d1ba4734e65cc397 ++
      wordBlock 11 60 0x3607c1082006a0d81a03306e0e00c81a02a0500b01302405c0c0320620b41702c0560a81783001c03c0680c0200440200500e0180000100400c0580a01002629c548c918e314618c117e2ec5e8b916e2cc5a ++
      wordBlock 11 60 0x1ba36c6e0f11e03bc770d91b03546a0d71ac1202384608a128248440861682c8580ae1702d8560aa104210520a2140278540a61382683f0801302582604e094120280520ec1e03a0720f41f0220460740f01c ++
      wordBlock 11 60 0x23e4889091e21c4348c11721842c8490a22c454821072104188290320445089912222440879012003f47e0ff1fc3dc7b0fb1f43e47c0ed1d83d47a0eb1d439c748e81cc390718e51c4384798f21c037c6d0de ++
      wordBlock 11 60 0x40a8190ca1a42e86101a04404801009fe3fe8590aa1242884509a0f4207f0fe9fa3f67d8fb9f23e67d0fa9f83f2550a99562aa578ae95c2b6560ab95a2b2534a714f298528a59502a45448d11923846c8e920 ++
      wordBlock 11 60 0x4c699130a6c4d69a934a4748c9152223d47890d2123b474905202394708d91aa3747e8f91a2334608bd192314448851222344c8951622b4548a51722d45089d0fa2041a83905a0c43a8790da1c41282903a08 ++
      wordBlock 11 60 0x65ec9192b2c65ac8991b2a652cad94320642c7d8f31762cc6d8d31d638c4588313624c558a30f61cc658c30c61ac2985b096109e53d2774f09d53b2734e89f93ea7c4f69c1392714dc9b537a664ce9a132a62 ++
      wordBlock 11 60 0x706df1bdb82702dd9bab7a6f2de1bbb706dedd1b9b726e2d45a83576acd35a634e69ed2da53496aad51a9b5268cd15a4347688d0da134166ccd59a34067ecc598333664cf99eb3c676ce99cb3866ec9993b2e ++
      wordBlock 11 60 0x82f04207c1682b0360640e81705209c0a81302203bf77f100e0240680afd9fabf47e7006014007feff9febfc7f6fe9fcbf27e2fc1f7bee7dafadf63e97d4f9df43e57ccf91f1be27c2e01bfb8670adf9beb84 ++
      wordBlock 11 21 0x4218450aa14c1c8370820fc1d83d06a0cc248470961342884f04a08c18).toArray

theorem row3816_length : List.length BetaIrreducible2Expanded.m3816.bad = 1461 := by decide +kernel

theorem row3816_window0 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 0 100 = true := by decide +kernel

theorem row3816_window1 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 100 100 = true := by decide +kernel

theorem row3816_window2 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 200 87 = true := by decide +kernel

theorem row3816_window3 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 287 70 = true := by decide +kernel

theorem row3816_window4 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 357 59 = true := by decide +kernel

theorem row3816_window5 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 416 53 = true := by decide +kernel

theorem row3816_window6 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 469 48 = true := by decide +kernel

theorem row3816_window7 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 517 44 = true := by decide +kernel

theorem row3816_window8 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 561 41 = true := by decide +kernel

theorem row3816_window9 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 602 39 = true := by decide +kernel

theorem row3816_window10 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 641 36 = true := by decide +kernel

theorem row3816_window11 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 677 35 = true := by decide +kernel

theorem row3816_window12 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 712 33 = true := by decide +kernel

theorem row3816_window13 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 745 32 = true := by decide +kernel

theorem row3816_window14 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 777 30 = true := by decide +kernel

theorem row3816_window15 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 807 29 = true := by decide +kernel

theorem row3816_window16 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 836 28 = true := by decide +kernel

theorem row3816_window17 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 864 28 = true := by decide +kernel

theorem row3816_window18 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 892 27 = true := by decide +kernel

theorem row3816_window19 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 919 26 = true := by decide +kernel

theorem row3816_window20 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 945 25 = true := by decide +kernel

theorem row3816_window21 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 970 25 = true := by decide +kernel

theorem row3816_window22 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 995 24 = true := by decide +kernel

theorem row3816_window23 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1019 23 = true := by decide +kernel

theorem row3816_window24 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1042 23 = true := by decide +kernel

theorem row3816_window25 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1065 22 = true := by decide +kernel

theorem row3816_window26 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1087 22 = true := by decide +kernel

theorem row3816_window27 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1109 22 = true := by decide +kernel

theorem row3816_window28 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1131 21 = true := by decide +kernel

theorem row3816_window29 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1152 21 = true := by decide +kernel

theorem row3816_window30 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1173 20 = true := by decide +kernel

theorem row3816_window31 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1193 20 = true := by decide +kernel

theorem row3816_window32 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1213 20 = true := by decide +kernel

theorem row3816_window33 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1233 19 = true := by decide +kernel

theorem row3816_window34 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1252 19 = true := by decide +kernel

theorem row3816_window35 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1271 19 = true := by decide +kernel

theorem row3816_window36 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1290 19 = true := by decide +kernel

theorem row3816_window37 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1309 18 = true := by decide +kernel

theorem row3816_window38 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1327 18 = true := by decide +kernel

theorem row3816_window39 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1345 18 = true := by decide +kernel

theorem row3816_window40 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1363 18 = true := by decide +kernel

theorem row3816_window41 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1381 17 = true := by decide +kernel

theorem row3816_window42 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1398 17 = true := by decide +kernel

theorem row3816_window43 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1415 17 = true := by decide +kernel

theorem row3816_window44 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1432 17 = true := by decide +kernel

theorem row3816_window45 : Scalars.locatedWindow BetaIrreducible2Expanded.m3816.bad beta1betaModes.m3816.bad row3816_addresses 1449 12 = true := by decide +kernel

theorem row3816 : Scalars.Receipt GateBits.models[3]! 3816 beta1betaModes.m3816.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible2Modes.m3816) (expanded := BetaIrreducible2Expanded.m3816.bad)
    (ids := BetaPrefixes.p33) (addresses := row3816_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible2Book.complete3816
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3816_window0 row3816_window1) row3816_window2) row3816_window3) row3816_window4) row3816_window5) row3816_window6) row3816_window7) row3816_window8) row3816_window9) row3816_window10) row3816_window11) row3816_window12) row3816_window13) row3816_window14) row3816_window15) row3816_window16) row3816_window17) row3816_window18) row3816_window19) row3816_window20) row3816_window21) row3816_window22) row3816_window23) row3816_window24) row3816_window25) row3816_window26) row3816_window27) row3816_window28) row3816_window29) row3816_window30) row3816_window31) row3816_window32) row3816_window33) row3816_window34) row3816_window35) row3816_window36) row3816_window37) row3816_window38) row3816_window39) row3816_window40) row3816_window41) row3816_window42) row3816_window43) row3816_window44) row3816_window45); rw [row3816_length]; exact h))

def row3834_addresses : Array Nat := (wordBlock 8 60 0x5f5e5d5c5b5a5958575655543b3a39383736353433323130252423221f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x545958575647464342454441403f3d3e3c2f2e2d2c21201b1a161713121c1d181914150e0f08090203010011100c0b0d0a0705060474737271706f60 ++
      wordBlock 8 60 0x4e4f53524c4d4a4b49482b2a2928272616171d1c14151a1b1213191809081011050706040e0f030102000c0d0b0a807f7e7d7c7b6567666463626155 ++
      wordBlock 8 21 0x7a79787776756e6d6c6b6a69685756555459585051).toArray

theorem row3834_length : List.length BetaIrreducible0Expanded.m3834.bad = 201 := by decide +kernel

theorem row3834_window0 : Scalars.locatedWindow BetaIrreducible0Expanded.m3834.bad beta1betaModes.m3834.bad row3834_addresses 0 100 = true := by decide +kernel

theorem row3834_window1 : Scalars.locatedWindow BetaIrreducible0Expanded.m3834.bad beta1betaModes.m3834.bad row3834_addresses 100 100 = true := by decide +kernel

theorem row3834_window2 : Scalars.locatedWindow BetaIrreducible0Expanded.m3834.bad beta1betaModes.m3834.bad row3834_addresses 200 1 = true := by decide +kernel

theorem row3834 : Scalars.Receipt GateBits.models[3]! 3834 beta1betaModes.m3834.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible0Modes.m3834) (expanded := BetaIrreducible0Expanded.m3834.bad)
    (ids := BetaPrefixes.p33) (addresses := row3834_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible0Book.complete3834
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3834_window0 row3834_window1) row3834_window2); rw [row3834_length]; exact h))

theorem row4540 : Scalars.Receipt GateBits.models[3]! 4540 beta1betaModes.m4540.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible24Modes.m4540) (expanded := BetaIrreducible24Expanded.m4540.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 4 30 0xa327815604b5623087419876543210).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible24Book.complete4540
    (by decide +kernel) (by decide +kernel)

theorem row4546 : Scalars.Receipt GateBits.models[3]! 4546 beta1betaModes.m4546.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible20Modes.m4546) (expanded := BetaIrreducible20Expanded.m4546.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 60 0x1c2b2baa8a5b69349140f38d3175955092061432ca1c40607de75c6585d65544d24503ce34c2ca2481c61440c0 ++
      wordBlock 6 27 0x279669238a13ce34c5d65544d24501852ca109203).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible20Book.complete4546
    (by decide +kernel) (by decide +kernel)

theorem row4548 : Scalars.Receipt GateBits.models[3]! 4548 beta1betaModes.m4548.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible9Modes.m4548) (expanded := BetaIrreducible9Expanded.m4548.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 60 0x6da6588e28603ce34c5d65544d24502c5103db2c709e69648e28607de75c6da6585d65544d24503ce34c182040 ++
      wordBlock 6 48 0xeb9e37aaba686da6588e28607de75c4d24503ce34c5d6554288247ef5d33beeb6c7de75c).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible9Book.complete4548
    (by decide +kernel) (by decide +kernel)

def row4564_addresses : Array Nat := (wordBlock 7 60 0x8d16243850603466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 ++
      wordBlock 7 60 0xcaf5fbe76e9abc72e1bb6488d1204274e1b3268b1552a13a64a7cf182e4888b14101820200a131e3880d181c4880c1664b9526447 ++
      wordBlock 7 60 0x9b4e951a13ce9c3668ca9509d2a6305d22344810962a7cf0b14509871220305244418208040101e3868ce3c366bcdbf76dd5a7467 ++
      wordBlock 7 18 0x31e4c586ce0bd7eedcb76ac55af5a754).toArray

theorem row4564_length : List.length BetaIrreducible18Expanded.m4564.bad = 198 := by decide +kernel

theorem row4564_window0 : Scalars.locatedWindow BetaIrreducible18Expanded.m4564.bad beta1betaModes.m4564.bad row4564_addresses 0 100 = true := by decide +kernel

theorem row4564_window1 : Scalars.locatedWindow BetaIrreducible18Expanded.m4564.bad beta1betaModes.m4564.bad row4564_addresses 100 98 = true := by decide +kernel

theorem row4564 : Scalars.Receipt GateBits.models[3]! 4564 beta1betaModes.m4564.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible18Modes.m4564) (expanded := BetaIrreducible18Expanded.m4564.bad)
    (ids := BetaPrefixes.p33) (addresses := row4564_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible18Book.complete4564
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join row4564_window0 row4564_window1); rw [row4564_length]; exact h))

def row4780_addresses : Array Nat := (wordBlock 8 60 0x696867666564635857565552513a3938373635343332312e2d2c2b2a292827262524232221201f1e1d1c1b100f0e0d0c0b0a09080706050403020100 ++
      wordBlock 8 60 0x61625f6054534d4e4f50494a4b4c4847302f2a292726242c2b282521201e1d1b23221f1c1514131112070605040100030209080b0a7d6f6e6d6c6b6a ++
      wordBlock 8 60 0x43464542413e3d403f3c3b27262c2b252a2924281e1d23221c21201b1f191a181617010003020b0a0908050407068c7c7b7a79787774767571707273 ++
      wordBlock 8 21 0x8b8a898887858682848381807e7f5d5e5b5c5a5944).toArray

theorem row4780_length : List.length BetaIrreducible17Expanded.m4780.bad = 201 := by decide +kernel

theorem row4780_window0 : Scalars.locatedWindow BetaIrreducible17Expanded.m4780.bad beta1betaModes.m4780.bad row4780_addresses 0 100 = true := by decide +kernel

theorem row4780_window1 : Scalars.locatedWindow BetaIrreducible17Expanded.m4780.bad beta1betaModes.m4780.bad row4780_addresses 100 100 = true := by decide +kernel

theorem row4780_window2 : Scalars.locatedWindow BetaIrreducible17Expanded.m4780.bad beta1betaModes.m4780.bad row4780_addresses 200 1 = true := by decide +kernel

theorem row4780 : Scalars.Receipt GateBits.models[3]! 4780 beta1betaModes.m4780.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible17Modes.m4780) (expanded := BetaIrreducible17Expanded.m4780.bad)
    (ids := BetaPrefixes.p33) (addresses := row4780_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible17Book.complete4780
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row4780_window0 row4780_window1) row4780_window2); rw [row4780_length]; exact h))

theorem row4782 : Scalars.Receipt GateBits.models[3]! 4782 beta1betaModes.m4782.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible6Modes.m4782) (expanded := BetaIrreducible6Expanded.m4782.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 60 0x6da6534943d140e30d2cad33cb1b2b9237e075e4944d03d12451881f0beeb669628585d65544d24503c40c2040 ++
      wordBlock 6 9 0x38df6d69aa89dc).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible6Book.complete4782
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.BetaScalarReceipts72
