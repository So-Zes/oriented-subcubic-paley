module

public import Draft.Core.GateRowsData.BetaIrreducible0Book
public import Draft.Core.GateRowsData.BetaIrreducible0Expanded
public import Draft.Core.GateRowsData.BetaIrreducible2Book
public import Draft.Core.GateRowsData.BetaIrreducible2Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts73

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row4788_addresses : Array Nat := (wordBlock 11 60 0x760e81c83806e0d81a8340660c81883005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800 ++
      wordBlock 11 60 0x146288508a013e2784e89c1362684c89812e2584a8940ce198328640c6188308600be1782e85c0b61682c8580ae1582a8540a61482885009e1382684c0961282484808e118228440861082084007e0f81e83c ++
      wordBlock 11 60 0x2825009f93e27a4f09d93a2724e09b93626a4d0999322624c09792e25a4b09592a2524a09392624a490919222424808f91e23a4708d91a2324608b91622a450899122222b8568ac1562a8548a814e298528a4 ++
      wordBlock 11 60 0x3746e4dc1b736c6d4da1b33646c4d81af35c6b4d61ab3546a4d41a734c694d21a32ca590b19622c2580af95e2ba570ad95a2b2560ab9562aa550a99522a2540a794e29a530a594a292520a394628a510a1942 ++
      wordBlock 11 60 0x53ca754e29b4fa9f13da7a4f29e13ba764ea9d139a724e29c137a6e4da9b135a6a4d29a133a664ca99131a624c29812fa5e4ba9712da5a4b29612ba564aa724e41c738c714e21c3384704e01bf37c6f4de1bb ++
      wordBlock 11 60 0x6b6d69acb586aed59aab546a6d49a8b5069ed39662cb594b25642c758cb15622c3584b05602bf57caf55e2bb574ae55c2b756cad55a2b3564ac5582af55cab5562ab554aa5542a754ca95522a3544a855029f ++
      wordBlock 11 60 0x72ee59cab94726e49c8b9071ee39c6b8c716e29c4b8870ee19c2b84706e09c0b806fedf9beb7c6f6de9bcb786eedd9bab746e6dc9b8b706dedb9b6b6c6d6da9b4b686ced99b2b646c6d89b0b606bed79aeb5c ++
      wordBlock 11 60 0x7f8fedfd3f97f0fddfb3f57e8fcdf93f178ef19e2bc4786f09e0bc077eef9debbc776ee9dcbb876eed9dabb4766ec9d8bb075eeb9d6bac756ea9d4ba874ee99d2ba4746e89d0ba073ee79ceb9c736e69ccb98 ++
      wordBlock 11 60 0x6a0dc1a03a0720ec1c02b054080108180320700e81b0340540a0100220340601602e0480980e01e00c010010000240400b0140140200700d03e0740d81902e0540981101e0340580900e01401800ffdff3fd ++
      wordBlock 11 60 0x118248498901222284588811220442884106208348680d61a83706c0de1b4430870fe1f43d8800fc1f03d0790f01dc3a8730e21d83a0720e00cc188300640bc1682c05c08c1102504809c130290500780f836 ++
      wordBlock 11 60 0x2fa608c017e2f85ec9392223446c8e11d2504949312324847c8f1212404608a9122224648b91622844c8690e21842c8510921e4408410720841882902206404800fd1f83e07c8fa1f63fc7f0f61ee2384788d ++
      wordBlock 11 60 0x49a92d2623446a67cd01a2342674cf19c336668c9992332660cb99532c650c898f320638c69792ee5b8b616a2d05b4b59692ce5e8bc1762e85c8b81752e65c4b7966318628c4186316624c398530860cc097f ++
      wordBlock 11 60 0x514a3141281506a013fa7e512a1d4328850aa112e25b4b49652c2574ac9553025f4bc97529a544a294918a304668c91722f4929011f23c4748fd1ea3b4728e12524748a90d2424648890920a3746c93d27250 ++
      wordBlock 11 60 0x68cd1da4345684d0da233d678d2da534d698ced9d32764cc859031d638cd19933066accd98b2f65acad94b2e658ca994338672cd99bb2464ac8991b1f63ca5149a9a532a614ba9652aa4948a9051ea3946a8b ++
      wordBlock 11 60 0x6dadb1b53686ccdadb4b676cad8db0b5f6bad89b035e6b8d69abb646b6d65ac3566aad4da8b4f6a8d49a834e722e39c638a710e35c5b8970ee15c939071ee19c2383702dfdbeb82700df9be341680cfd9f349 ++
      wordBlock 11 60 0x7cefadf63e67c8f95f1be17c4f39e6bcc7b0f79ee3da7bef75edbd97aef81e7bd57a6f45eb3d47a4f41e5bca792f21cc397734e65ca39372ce55cf39d738e6db9b716dedb9bdb796eedd5bd3786ecdd1b9370 ++
      wordBlock 11 60 0x2e0580700f0280540600d0260480280400e018008000060080580a0120223b4758e91ce30c608bf17a354708dd1b238c6f8db1ae314688cd19234c678cb18e394598b11762e45b8b4fc1f7bee7dafa9f43e9 ++
      wordBlock 11 60 0x1602c8578ce19a324660c819631c650c6188314618bf1842f8608bd1802f011825048088138290500981d8380740e41b83406c0d41082005a0b01782e0620c01983203c07c1502b03406c0c81803807408011 ++
      wordBlock 11 60 0x24a4988a91922844c8c11222245c8b0f31e43d07a8ee1de3c4780ec1da384710e31bc3746f8e01cc3a4728e41d039c750eb1b836c6c0d71aa3586a0d31b4364690d11a033c5b8b91702ec5d0b41662d85a8b1 ++
      wordBlock 11 60 0x3a6754e91cc396734e51ec3c27acec9dd3c0770ef9db3bc768f51d83c4798f49e53d0790f39e33ae758f89f43e07ccf79f23dc7b4fe9f93f87e0fd9f73f47d8fa9222504809091e23e49c8d91a23a47091924 ++
      wordBlock 11 60 0x4be9792ea5c4b69692ca2a4568b116a2945089d1320941488d0d2164328550c21442e84d0921143e8890f22143a8810e21b42083d0720c41a82d12a2441081d01a0440a81900a023fe800ff1d13a073ce71d4 ++
      wordBlock 11 60 0x5debb97bafa5ecbe57aaf85e8bf980afd600bf17fafb608c15813035d8bb5752eb5e6bc974ae85cab9173ae65c2b8171ae25b8b6d6fade5b4b656ead059cb3d66ad85aeb516aad65a6b45692584ae9592aa60 ++
      wordBlock 11 60 0x722e15c838f708e0dbfb826fce05beb806f8dc5bdb776f4dd9bcb756f0dd1b83736dedb9b936d6d8da1b5b676d4d99b4b6561ac3187b0e62ec598a315626c4988311616c298db1a632c6184b085e2bc183b06 ++
      wordBlock 11 60 0x84307a0fc168350760cc1c83106e0bc138250460839672ae51c9b9c736e79ceb9872ee69ccb5a6c8d65ac3636bed89af3616bad81ae3576b6d59aab516a8d41a9b4f6a4d39c738a71ae25c6388716e1dc9386 ++
      wordBlock 11 57 0x4578ad1562a4428831021fc4b89f14a2745189b1422644388f12a2344988b1222245387d0f61e43b8750e61c43786d0d616c2c85d0ae1a4338630c21942f8550a60ac148510821242784709a11425).toArray

theorem row4788_length : List.length BetaIrreducible2Expanded.m4788.bad = 1497 := by decide +kernel

theorem row4788_window0 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 0 100 = true := by decide +kernel

theorem row4788_window1 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 100 100 = true := by decide +kernel

theorem row4788_window2 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 200 87 = true := by decide +kernel

theorem row4788_window3 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 287 70 = true := by decide +kernel

theorem row4788_window4 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 357 59 = true := by decide +kernel

theorem row4788_window5 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 416 53 = true := by decide +kernel

theorem row4788_window6 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 469 48 = true := by decide +kernel

theorem row4788_window7 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 517 44 = true := by decide +kernel

theorem row4788_window8 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 561 41 = true := by decide +kernel

theorem row4788_window9 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 602 39 = true := by decide +kernel

theorem row4788_window10 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 641 36 = true := by decide +kernel

theorem row4788_window11 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 677 35 = true := by decide +kernel

theorem row4788_window12 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 712 33 = true := by decide +kernel

theorem row4788_window13 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 745 32 = true := by decide +kernel

theorem row4788_window14 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 777 30 = true := by decide +kernel

theorem row4788_window15 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 807 29 = true := by decide +kernel

theorem row4788_window16 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 836 28 = true := by decide +kernel

theorem row4788_window17 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 864 28 = true := by decide +kernel

theorem row4788_window18 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 892 27 = true := by decide +kernel

theorem row4788_window19 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 919 26 = true := by decide +kernel

theorem row4788_window20 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 945 25 = true := by decide +kernel

theorem row4788_window21 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 970 25 = true := by decide +kernel

theorem row4788_window22 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 995 24 = true := by decide +kernel

theorem row4788_window23 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1019 23 = true := by decide +kernel

theorem row4788_window24 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1042 23 = true := by decide +kernel

theorem row4788_window25 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1065 22 = true := by decide +kernel

theorem row4788_window26 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1087 22 = true := by decide +kernel

theorem row4788_window27 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1109 22 = true := by decide +kernel

theorem row4788_window28 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1131 21 = true := by decide +kernel

theorem row4788_window29 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1152 21 = true := by decide +kernel

theorem row4788_window30 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1173 20 = true := by decide +kernel

theorem row4788_window31 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1193 20 = true := by decide +kernel

theorem row4788_window32 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1213 20 = true := by decide +kernel

theorem row4788_window33 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1233 19 = true := by decide +kernel

theorem row4788_window34 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1252 19 = true := by decide +kernel

theorem row4788_window35 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1271 19 = true := by decide +kernel

theorem row4788_window36 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1290 19 = true := by decide +kernel

theorem row4788_window37 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1309 18 = true := by decide +kernel

theorem row4788_window38 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1327 18 = true := by decide +kernel

theorem row4788_window39 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1345 18 = true := by decide +kernel

theorem row4788_window40 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1363 18 = true := by decide +kernel

theorem row4788_window41 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1381 17 = true := by decide +kernel

theorem row4788_window42 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1398 17 = true := by decide +kernel

theorem row4788_window43 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1415 17 = true := by decide +kernel

theorem row4788_window44 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1432 17 = true := by decide +kernel

theorem row4788_window45 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1449 17 = true := by decide +kernel

theorem row4788_window46 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1466 16 = true := by decide +kernel

theorem row4788_window47 : Scalars.locatedWindow BetaIrreducible2Expanded.m4788.bad beta1betaModes.m4788.bad row4788_addresses 1482 15 = true := by decide +kernel

theorem row4788 : Scalars.Receipt GateBits.models[3]! 4788 beta1betaModes.m4788.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible2Modes.m4788) (expanded := BetaIrreducible2Expanded.m4788.bad)
    (ids := BetaPrefixes.p33) (addresses := row4788_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible2Book.complete4788
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row4788_window0 row4788_window1) row4788_window2) row4788_window3) row4788_window4) row4788_window5) row4788_window6) row4788_window7) row4788_window8) row4788_window9) row4788_window10) row4788_window11) row4788_window12) row4788_window13) row4788_window14) row4788_window15) row4788_window16) row4788_window17) row4788_window18) row4788_window19) row4788_window20) row4788_window21) row4788_window22) row4788_window23) row4788_window24) row4788_window25) row4788_window26) row4788_window27) row4788_window28) row4788_window29) row4788_window30) row4788_window31) row4788_window32) row4788_window33) row4788_window34) row4788_window35) row4788_window36) row4788_window37) row4788_window38) row4788_window39) row4788_window40) row4788_window41) row4788_window42) row4788_window43) row4788_window44) row4788_window45) row4788_window46) row4788_window47); rw [row4788_length]; exact h))

def row4806_addresses : Array Nat := (wordBlock 10 60 0x1ec7a1e4781dc761d4741cc721c4701bc6e1b46c0f43c0ec3a0e4380dc360d4340cc320c4300741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x2dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c ++
      wordBlock 10 60 0x4d9354d1334c9314c12f4b92d4b12b4a9294a1274992549123489214811f4791d470d835cd6354d434cd2344d033cce334cc32cca324c831cc6314c430cc2304c02fcbe2f4bc2ecba2e4b8 ++
      wordBlock 10 60 0x89e268962488e228862087e0c82e0a8260881e068160480e02806007fdfe7f5fc7edfa7e5f87ddf67d5f47cdf27c5f07bd4b52949521475194551143509415013f4f93d4f13b4e9394e137 ++
      wordBlock 10 60 0xa368ca2e8aa2688a1e86a1684a0e82a06809fe7e9f67c9ee7a9e6789de769d6749ce729c6709be6e9b66c9ae6a9a66899e669966498e629866097e5e9765c96e5a9665895e569562a8a628 ++
      wordBlock 10 60 0xb26c8b1ec6b16c4b0ec2b06c0afebeaf6bcaeebaae6b8adeb6ad6b4aceb2ac6b0abeaeab6acaaeaaaa6a8a9ea6a96a4a8ea2a86a0a7e9ea769ca6e9aa6698a5e96a5694a4e92a4690a3e8e ++
      wordBlock 10 60 0x1005cdb35cd333ccb31cc32fcbb2dcb32bcab29ca327c9b25c9323c8b21c831fc7b1dc731bc6b19c6317c5b15c5313c4b11c430fc3b0dc330bc2b09b56d4b4ed2b46d0b3eceb36ccb2eca ++
      wordBlock 10 60 0x21c862148420c812087f200761d4781dc7d1f07b1e8791a86b1a46819867194641785f1806118c620b82f0a4280b42c0ac2a07c1e08420090250882609c230180702c0a0200900c0200001 ++
      wordBlock 10 60 0x390e2380de38ce137cdd3b0ea3a0e63ace939ce53b8fd3ecf93f8fc3e8f83dcf53ccf13d8f43c8f03bced368d92348c22c8a2509524c922409123c8e2207e1c06f1b86d1b0711c8731d089 ++
      wordBlock 10 60 0x71dc6705c3709d4749d0755d3745cf739dc769d8775db765d7759c8725cd731ca72dbf70117459124450d4391043d1a4611b46514455134250a4310b41d08370db409014190541103400ff ++
      wordBlock 10 60 0x94e529465093e4d93a4b9324a9261e8761c86e1a8661384a118421483e0e8361885e16855f67d5f47cdf27c5f07bdfa7e5f87ddee7b5eb7b1e87a5ea799e777de1781de791e578de2715c4 ++
      wordBlock 10 60 0xa2a8ca2e86a1687a2290a3e8ea36749ca709ba739c66f9b66c9aa6899a6b9a6679966498a6097a639865f9765c96a5895a5b9665795684a0a809fa83a067f9f67c9ea789da7b9e6779d654 ++
      wordBlock 10 60 0xbdaf7be304c0f07c1b08c16f5bd2ebbaad9b62f1bc2f2bceefbbaecbb6e2ba2e6b92e9b9ee5b8edab82deb72e1b7eddb6ed7b5a9ea769ca6e96a5698a5e92a46a0a7ea2a869aa6694a4e89 ++
      wordBlock 10 60 0x140400803f0fc2f07c0ef3bbf17c4effbeef7a8e9fa5e9ba3e93a2e87a0e7f9eecbb3ee7b7ed7baee3b6ed3b1ea7afeb7abec3aeeb3aae6399e779ce6f9abfafdc0b00c06ffbeefabf2f9 ++
      wordBlock 10 60 0x1d8881c06f1b86d1b0721c4741cc7f200812088721885210831745c15055144501485315c56164581685b13c4e1244812c4a1344c1144411c46100410fc4210c3e02408018070280b00001 ++
      wordBlock 10 60 0x53d4e5695e5855d5815c57d5b589665a5655a16459d635cd6f5c96e5c56d5c16c5ad785ed775e9765e5755d16a5314d2409123c8e2308d22c8a2549424c921f8891f47c1ec7a1e4771e075 ++
      wordBlock 10 60 0x6b5ac6adaa6659865d9e6859d6819c67d9b669a66a5a56a1a469da36899365192645966559063d876218d63983611856198b6298c62581609805f97f5f57c5615955d5654d525455055554 ++
      wordBlock 10 60 0x9964891e46916429063f9023d8fa4490e3c8ee3a8e6388de308be2d8b22e8ae368d6338d2318c9f27c5f07bdfa7e5f87ddf67d5f47cdb86e9b76e5be6f5b66edbc6c9b16cdb06bdae6d5b4 ++
      wordBlock 10 60 0xa6688a1e86a168ea368fa4289a2a8ca2e649826397e6297a619765c9625b95e5a95a5995684a02839fe829fa819f67c9e27b9de7a9da799d6749c2739be729ba719b66c9a26b99e6a99a69 ++
      wordBlock 10 60 0xd9b64da768d8f62d8760d7b5fd7756d5754d4f3ace74ed3752d4750d3f4cd2f43d1f4ad1b49d1748d133bcff42cfb41cf740cf338cde96a5698a5ea2a86a0a7e94a4e9ca6e9ea7692a469a ++
      wordBlock 10 54 0xe5794e5f96e438fe3b8de4b91e4f76dd778ddf8be3374dcf72dc770e0783e1f8ae1b89e1788e1382de77de037cdff7bdfb7adbf6edb76cdaf6ad5f58d6f5cd6b59d9f65).toArray

theorem row4806_length : List.length BetaIrreducible0Expanded.m4806.bad = 1254 := by decide +kernel

theorem row4806_window0 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 0 100 = true := by decide +kernel

theorem row4806_window1 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 100 100 = true := by decide +kernel

theorem row4806_window2 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 200 87 = true := by decide +kernel

theorem row4806_window3 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 287 70 = true := by decide +kernel

theorem row4806_window4 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 357 59 = true := by decide +kernel

theorem row4806_window5 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 416 53 = true := by decide +kernel

theorem row4806_window6 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 469 48 = true := by decide +kernel

theorem row4806_window7 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 517 44 = true := by decide +kernel

theorem row4806_window8 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 561 41 = true := by decide +kernel

theorem row4806_window9 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 602 39 = true := by decide +kernel

theorem row4806_window10 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 641 36 = true := by decide +kernel

theorem row4806_window11 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 677 35 = true := by decide +kernel

theorem row4806_window12 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 712 33 = true := by decide +kernel

theorem row4806_window13 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 745 32 = true := by decide +kernel

theorem row4806_window14 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 777 30 = true := by decide +kernel

theorem row4806_window15 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 807 29 = true := by decide +kernel

theorem row4806_window16 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 836 28 = true := by decide +kernel

theorem row4806_window17 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 864 28 = true := by decide +kernel

theorem row4806_window18 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 892 27 = true := by decide +kernel

theorem row4806_window19 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 919 26 = true := by decide +kernel

theorem row4806_window20 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 945 25 = true := by decide +kernel

theorem row4806_window21 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 970 25 = true := by decide +kernel

theorem row4806_window22 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 995 24 = true := by decide +kernel

theorem row4806_window23 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 1019 23 = true := by decide +kernel

theorem row4806_window24 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 1042 23 = true := by decide +kernel

theorem row4806_window25 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 1065 22 = true := by decide +kernel

theorem row4806_window26 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 1087 22 = true := by decide +kernel

theorem row4806_window27 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 1109 22 = true := by decide +kernel

theorem row4806_window28 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 1131 21 = true := by decide +kernel

theorem row4806_window29 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 1152 21 = true := by decide +kernel

theorem row4806_window30 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 1173 20 = true := by decide +kernel

theorem row4806_window31 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 1193 20 = true := by decide +kernel

theorem row4806_window32 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 1213 20 = true := by decide +kernel

theorem row4806_window33 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 1233 19 = true := by decide +kernel

theorem row4806_window34 : Scalars.locatedWindow BetaIrreducible0Expanded.m4806.bad beta1betaModes.m4806.bad row4806_addresses 1252 2 = true := by decide +kernel

theorem row4806 : Scalars.Receipt GateBits.models[3]! 4806 beta1betaModes.m4806.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible0Modes.m4806) (expanded := BetaIrreducible0Expanded.m4806.bad)
    (ids := BetaPrefixes.p33) (addresses := row4806_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible0Book.complete4806
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row4806_window0 row4806_window1) row4806_window2) row4806_window3) row4806_window4) row4806_window5) row4806_window6) row4806_window7) row4806_window8) row4806_window9) row4806_window10) row4806_window11) row4806_window12) row4806_window13) row4806_window14) row4806_window15) row4806_window16) row4806_window17) row4806_window18) row4806_window19) row4806_window20) row4806_window21) row4806_window22) row4806_window23) row4806_window24) row4806_window25) row4806_window26) row4806_window27) row4806_window28) row4806_window29) row4806_window30) row4806_window31) row4806_window32) row4806_window33) row4806_window34); rw [row4806_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts73
