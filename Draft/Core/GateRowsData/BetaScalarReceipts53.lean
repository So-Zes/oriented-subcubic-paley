module

public import Draft.Core.GateRowsData.BetaIrreducible13Book
public import Draft.Core.GateRowsData.BetaIrreducible13Expanded
public import Draft.Core.GateRowsData.BetaIrreducible19Book
public import Draft.Core.GateRowsData.BetaIrreducible19Expanded
public import Draft.Core.GateRowsData.BetaIrreducible24Book
public import Draft.Core.GateRowsData.BetaIrreducible24Expanded
public import Draft.Core.GateRowsData.BetaIrreducible31Book
public import Draft.Core.GateRowsData.BetaIrreducible31Expanded
public import Draft.Core.GateRowsData.BetaIrreducible3Book
public import Draft.Core.GateRowsData.BetaIrreducible3Expanded
public import Draft.Core.GateRowsData.BetaIrreducible8Book
public import Draft.Core.GateRowsData.BetaIrreducible8Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts53

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3052_addresses : Array Nat := (wordBlock 11 60 0x8a110218420821001f83e07a0f01d83a0720e01b83606a0d0198320620c01782e05a0b01582a0520a01382604a090118220420800f81e03a0700d81a0320600b81602a0500981201a0300580a01200c01000 ++
      wordBlock 11 60 0x1ac3546a0d31a4344680cf19c334660cb194324640c718c314620c3184304600bf17c2f45e0660ca190318620c21802f85e0ba1702d85a0b21602b8560aa150298520a21402784e09a1302584a09212023846 ++
      wordBlock 11 60 0x392720e39c638a710e19c2382700df9be37a6f0dd9ba3726e0db9b636a6d0d99b23626c0d79ae35a6b0d59aa3526a0d39a634a690ce99c332660c398630a610c1982302600700df1bc3746e0db1b43646c0d7 ++
      wordBlock 11 60 0x4849052023f47c8f51e23b4748e51c23746c8d51a2334648c51822f45c8b51622b4548a51422744c895122234448851021f43c780ef9de3ba770ed9da3b2760eb9d63aa750e99d23a2740e79ce39a730e59ca ++
      wordBlock 11 60 0x67acf19db3a672ce19bb3666acd199b32662cc197b2e65acb195b2a652ca193b2664ac9191b22632c618bb1662ac5189b124b49652c2574ac9552a2534a49452824f49c9352624b4949252424748c91522243 ++
      wordBlock 11 60 0xce1b00881001202c0500800e005e93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1780efddf3bd778eeddd3aa752ea1d3ba674ae91d1ba2742e81cfb9e73ae71c7b8e71ae31c5b8a70ed019fb3e ++
      wordBlock 11 60 0x14a2905309d14027c510a113c2384688911420c428841042684c89812e2484809b12c2544a09312223c4608b1102184387f1022003f0780f41e43a8730e21c83e07b0fa1dc3b0740dc1c03786d0d61a035069 ++
      wordBlock 11 60 0x2fa5f8be17b2f25e0b917f2f45dcbb1742ea5ccb816e2d85c4b796d2d659cb31692d05a8b29642c6584b01622bc570af95d2b62e45c0b71682cc590b11602a8548a81762e85b0b515e2b0570ad15629c5189c ++
      wordBlock 11 60 0x41c83507a0941482103a0643a8710da1342a8510620b40a80d00a004047fcfd9f23f07d8fa1f93ee7d4f99f03da7b8f61eb3e27bcf31e83d47a4f39e33ca790f11e1346688cd19b32a650cb996324644c9990 ++
      wordBlock 11 60 0x600bf97eafc5f6be57c2f75ecc057fafa5eabc177af15d2b99752e85cec0981af35e4bd176aeb5dcbb171ae55c8b896eadc5b6b5d6b2e15c0b7d6f2d95b0b696aa043fc7f4fe1fa4348650c21742c84908a10 ++
      wordBlock 11 60 0x726e51c8b9072ae49c4384706e05bfb7d6f6df9be37a70ce15c13806f2db1b5b766e8dd5bc3776e6db9b6b726e2dbdb836a6d0da590b1f63cc759031c636c6987b1061ac3986305608c1988b09610c2d85307 ++
      wordBlock 11 60 0x1d63cc740e71d2398750e41c6394710e101e038050090160140300482504607c0e80f04e0840b8130360640a81101a01c0280300202c047fcffdfebfc7f6eddd63b9770ed1d9bb676aec9d8baf760eb9d6bab ++
      wordBlock 11 60 0x23846c9312724a4909191a26a4648c11722c4d0999302644c4979032044548a1012003f87f91021e438869132184488590a212420889071f83f4829062083e87c8fb1f03c8788f01ee3b8778ed1ea3d87a0ec ++
      wordBlock 11 60 0x33e678c718d31862cc518931e620a915129e540ad15929c560a69572aa558aa153292530a414b28e528a314128050ca113d27e4f89e1452884ec9d13826e4e49b1222424809712d2584ac9511e23a47c94928 ++
      wordBlock 11 60 0x52a9e544a8850ea1942a94524a4d48a8f520a0542283504a014728d5189f53fa7e516a293e2784ee9d53b2744f69b1382734de9c9372714da9a13526b4ce99934a654be98d312644c29752e25e4b6980d09a0 ++
      wordBlock 11 60 0x5a0b21652c958eb3d662ce59ab2d5babd578aed5d2b656aad159ab9564ae158ac5588b19572ad560ab157ac2586aad54aaa580afd60abe54ea99542a5538a6d5229a532a85502a3544a7d4ea9e5309e94ba96 ++
      wordBlock 11 60 0x7b8f6ded3d77acf51eabd97b0f4dcc397736e69ccb96712d71adb606b0d69abb566b2d55afb5e6a8d75a9b526a2d31a7b5069cd35b3b626c2d99b2b646c6d2da4b4a690d15a234668ed0da13415a6b51692d1 ++
      wordBlock 11 30 0x1f8bf07f4fe5f7bf87dcfddfa3f67e6fd5f93ed7d2fa1f53e77d8fadf33e57c6f89f23df7bcf85f03dd).toArray

theorem row3052_length : List.length BetaIrreducible19Expanded.m3052.bad = 1050 := by decide +kernel

theorem row3052_window0 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 0 100 = true := by decide +kernel

theorem row3052_window1 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 100 100 = true := by decide +kernel

theorem row3052_window2 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 200 87 = true := by decide +kernel

theorem row3052_window3 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 287 70 = true := by decide +kernel

theorem row3052_window4 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 357 59 = true := by decide +kernel

theorem row3052_window5 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 416 53 = true := by decide +kernel

theorem row3052_window6 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 469 48 = true := by decide +kernel

theorem row3052_window7 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 517 44 = true := by decide +kernel

theorem row3052_window8 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 561 41 = true := by decide +kernel

theorem row3052_window9 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 602 39 = true := by decide +kernel

theorem row3052_window10 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 641 36 = true := by decide +kernel

theorem row3052_window11 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 677 35 = true := by decide +kernel

theorem row3052_window12 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 712 33 = true := by decide +kernel

theorem row3052_window13 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 745 32 = true := by decide +kernel

theorem row3052_window14 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 777 30 = true := by decide +kernel

theorem row3052_window15 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 807 29 = true := by decide +kernel

theorem row3052_window16 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 836 28 = true := by decide +kernel

theorem row3052_window17 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 864 28 = true := by decide +kernel

theorem row3052_window18 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 892 27 = true := by decide +kernel

theorem row3052_window19 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 919 26 = true := by decide +kernel

theorem row3052_window20 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 945 25 = true := by decide +kernel

theorem row3052_window21 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 970 25 = true := by decide +kernel

theorem row3052_window22 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 995 24 = true := by decide +kernel

theorem row3052_window23 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 1019 23 = true := by decide +kernel

theorem row3052_window24 : Scalars.locatedWindow BetaIrreducible19Expanded.m3052.bad beta1betaModes.m3052.bad row3052_addresses 1042 8 = true := by decide +kernel

theorem row3052 : Scalars.Receipt GateBits.models[3]! 3052 beta1betaModes.m3052.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible19Modes.m3052) (expanded := BetaIrreducible19Expanded.m3052.bad)
    (ids := BetaPrefixes.p331) (addresses := row3052_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible19Book.complete3052
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3052_window0 row3052_window1) row3052_window2) row3052_window3) row3052_window4) row3052_window5) row3052_window6) row3052_window7) row3052_window8) row3052_window9) row3052_window10) row3052_window11) row3052_window12) row3052_window13) row3052_window14) row3052_window15) row3052_window16) row3052_window17) row3052_window18) row3052_window19) row3052_window20) row3052_window21) row3052_window22) row3052_window23) row3052_window24); rw [row3052_length]; exact h))

def row3054_addresses : Array Nat := (wordBlock 9 60 0x359a8d26833998ca6431988c2602f978ba5c198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c018080200 ++
      wordBlock 9 60 0x8a44e25118843e1d0d8642e15098441e0d058240e0501803fdfcfd7e3edf4f97c3ddecf570b81bede6eb71b6da6cb61aed66ab51a6d268b419ec461b0982be5eae8da6c ++
      wordBlock 9 60 0x2d164b05728150a651291549c4f2210c7c3d200fc74381b904843c1d8e46c351a01c0c05026a34fa6d2e933b9ccde6b3398cae1b0b7abcde2ef76badd2e772b8db6d715 ++
      wordBlock 9 60 0xa5d529f4da53cde2f2783b1d6ea74bd1deed77399cae47439dc6e266b3998cb5fb0178b95a2cd62b2572b558b85bad96aaf582a556aa54158944924134984b239188a5b ++
      wordBlock 9 60 0x379b8160a0482371b7db6d769a3d1683439fcf65f2993c0e02ff7ec260f057dbe5eee16cb2d92b959ac55ed569b459ecd62b0d7ec163aed7ab55bab556a350a9d4a9d4c ++
      wordBlock 9 60 0x643198abb50a994ea452a7d3ca04da75389a51a892e994c259149548a492893482210e8947a391a8c45a05088541a090c803f9f8fa783b9d8ea7c3a1ccf47b391c4f270 ++
      wordBlock 9 60 0xc4e230f6fb750681499fcfa7b48a3d1a8b449d4ee73389e4de6d43a14d6693097cba5b33964ae652a98ca6492291c9643208fc7a511d93c9a39198c46e35178b32992c7 ++
      wordBlock 9 21 0x1b3d96c75fb0d76b757acd56a72d92c8e431f8dc7633178a).toArray

theorem row3054_length : List.length BetaIrreducible8Expanded.m3054.bad = 441 := by decide +kernel

theorem row3054_window0 : Scalars.locatedWindow BetaIrreducible8Expanded.m3054.bad beta1betaModes.m3054.bad row3054_addresses 0 100 = true := by decide +kernel

theorem row3054_window1 : Scalars.locatedWindow BetaIrreducible8Expanded.m3054.bad beta1betaModes.m3054.bad row3054_addresses 100 100 = true := by decide +kernel

theorem row3054_window2 : Scalars.locatedWindow BetaIrreducible8Expanded.m3054.bad beta1betaModes.m3054.bad row3054_addresses 200 87 = true := by decide +kernel

theorem row3054_window3 : Scalars.locatedWindow BetaIrreducible8Expanded.m3054.bad beta1betaModes.m3054.bad row3054_addresses 287 70 = true := by decide +kernel

theorem row3054_window4 : Scalars.locatedWindow BetaIrreducible8Expanded.m3054.bad beta1betaModes.m3054.bad row3054_addresses 357 59 = true := by decide +kernel

theorem row3054_window5 : Scalars.locatedWindow BetaIrreducible8Expanded.m3054.bad beta1betaModes.m3054.bad row3054_addresses 416 25 = true := by decide +kernel

theorem row3054 : Scalars.Receipt GateBits.models[3]! 3054 beta1betaModes.m3054.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible8Modes.m3054) (expanded := BetaIrreducible8Expanded.m3054.bad)
    (ids := BetaPrefixes.p331) (addresses := row3054_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible8Book.complete3054
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3054_window0 row3054_window1) row3054_window2) row3054_window3) row3054_window4) row3054_window5); rw [row3054_length]; exact h))

def row3060_addresses : Array Nat := (wordBlock 10 60 0x1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220841805c160541404c120441003c070180200400 ++
      wordBlock 10 60 0x318c5310c3308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f2789d2709b1745c16c5a1645815c561545414c521445013c4e ++
      wordBlock 10 60 0x6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f5755d1705bd6e5accb328c9320c7 ++
      wordBlock 10 60 0x8922388a218821f87a1d8721b86a198621785a158521384a118420f83a0d8320b82a098220781a058120380a01801ff7f9fd7f1fb7e9f97e1f77d9f57d1f36ddb66d5b46cdb26c5b06bdae ++
      wordBlock 10 60 0xd6f5ad6758d5f56d5754d4f52d474ecab29ca327c9b25c9323c8b21c4710c3f0ec370cc2f0ac2708c1f06c1704c0efdbe6f8bdef6bd6f4bbeee8ca318c22f8ba2d8b22b8aa298a22789a25 ++
      wordBlock 10 60 0x1f87c1e4741c0711b86c1b46f18c621805f1a86b1a46819865190671845e0681c06c1903c1004c14048110340e00c0401780dff7edf77cdef7ade778ddf76dd774dcf72dc760d7f5ed775c ++
      wordBlock 10 60 0x57d5d5354e5314b5254150945511434f53c4ed3a5294851d465013e4fc962549023c8d2389424c9124897214832109a260992308b22888224872187a1e0761dc751cc72208811fc801f47b ++
      wordBlock 10 60 0x77dcf741d2745ce735cb731c470dba6e5c8725ca719c571dbf709c1701bd6f9bc6edb85ed7c5cd725c56c5a56a5a167585625715b569565555454d51541525655855d4f59564599635815e ++
      wordBlock 10 60 0xb0ec2b4ad1b4ed0b1ec5b12c0b06baae6b3ad2b2abeaeafebbafabdaf2b7adab5ae2b1ac1ef7a5ea79de87c1ed7b9eb7b1e6779dc76dd5775da75dd9761d6751d37c5f278de2785e0795e4 ++
      wordBlock 10 60 0xd1319c7f1ec771cc831bc6b17c6316c5714c4f12c0afbbf2fabd2f6bd6f2bcee9b9ee6ba2d4b56ecbb6eabaee1b82dfb7adab66d8b96e4b8ee2b76dcb6ed7b5accb36cbb2ac8b3eceb26c6 ++
      wordBlock 10 60 0x334db3301f07820074110481003c130500c02c0a02009eb3b0ebfaeeb7abeaba6ea7a8e9fa5e93a3e8ba1dbf6ada369d9f70dbb6ddb36bd9b65d8f64d8b61d434cd374ad2f48d2747d1b45 ++
      wordBlock 10 60 0x44d1140d08405023fd0041907411053f8f53ccf43f4f23c4f93f0fb3e0fa3dcf638cef3c0ee3b4e2384e93a8e73a0ec398e53ace0390df378da35cd8364dd370d6354d3348d1340d4338cf ++
      wordBlock 10 60 0x8fe3e8ea3b8f6398cd795e9775d9785b5314cd304c9394e12b4a9294bd2e4b52c49d264a12549123489214811f479374d9354d11d4711b4691045917465154610f4390d4311442d0a42512 ++
      wordBlock 10 60 0x9ee7c9be719ba709de769a26699e659926998a63986609aa6d96a599625f95e5d9725e96e569566c9ae5494e529465093e4e9324d91e4692e4892a49916448e23790e42906348d6368f240 ++
      wordBlock 10 60 0xbd2f6bc6f0ab2adaaeaaa6299a5a97a5694a7ea9aa2a7a7a9da72a6a96a4a8ea0a8aa1a6e9aa328ba268aa1a88a1687a4e84a0e92a4291a3e82a3a8da02819d6749fa7f9f6739ca7a9e678 ++
      wordBlock 10 60 0xe7b9de6f9ae6797e6396e5794e4f92e478ee438de338be3f89e2b87e2386e1783e1382e074fd0f42d0341cfb3fcf73ccef3acbf39ce337cdb35cd333cc732cc32ecb72ccaf01bff00bfaf5 ++
      wordBlock 10 3 0x39ce839f).toArray

theorem row3060_length : List.length BetaIrreducible3Expanded.m3060.bad = 963 := by decide +kernel

theorem row3060_window0 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 0 100 = true := by decide +kernel

theorem row3060_window1 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 100 100 = true := by decide +kernel

theorem row3060_window2 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 200 87 = true := by decide +kernel

theorem row3060_window3 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 287 70 = true := by decide +kernel

theorem row3060_window4 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 357 59 = true := by decide +kernel

theorem row3060_window5 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 416 53 = true := by decide +kernel

theorem row3060_window6 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 469 48 = true := by decide +kernel

theorem row3060_window7 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 517 44 = true := by decide +kernel

theorem row3060_window8 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 561 41 = true := by decide +kernel

theorem row3060_window9 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 602 39 = true := by decide +kernel

theorem row3060_window10 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 641 36 = true := by decide +kernel

theorem row3060_window11 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 677 35 = true := by decide +kernel

theorem row3060_window12 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 712 33 = true := by decide +kernel

theorem row3060_window13 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 745 32 = true := by decide +kernel

theorem row3060_window14 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 777 30 = true := by decide +kernel

theorem row3060_window15 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 807 29 = true := by decide +kernel

theorem row3060_window16 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 836 28 = true := by decide +kernel

theorem row3060_window17 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 864 28 = true := by decide +kernel

theorem row3060_window18 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 892 27 = true := by decide +kernel

theorem row3060_window19 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 919 26 = true := by decide +kernel

theorem row3060_window20 : Scalars.locatedWindow BetaIrreducible3Expanded.m3060.bad beta1betaModes.m3060.bad row3060_addresses 945 18 = true := by decide +kernel

theorem row3060 : Scalars.Receipt GateBits.models[3]! 3060 beta1betaModes.m3060.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible3Modes.m3060) (expanded := BetaIrreducible3Expanded.m3060.bad)
    (ids := BetaPrefixes.p331) (addresses := row3060_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible3Book.complete3060
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3060_window0 row3060_window1) row3060_window2) row3060_window3) row3060_window4) row3060_window5) row3060_window6) row3060_window7) row3060_window8) row3060_window9) row3060_window10) row3060_window11) row3060_window12) row3060_window13) row3060_window14) row3060_window15) row3060_window16) row3060_window17) row3060_window18) row3060_window19) row3060_window20); rw [row3060_length]; exact h))

def row3080_addresses : Array Nat := (wordBlock 10 60 0x16c5a1645815c56154340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400 ++
      wordBlock 10 60 0x3c4f03bcee3b4ec3acea3a4e839ce6394e438ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce334cc1c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c ++
      wordBlock 10 60 0x6759c66d9a6659865d966559464d926459063d8e6358c505404fd3e4f53c4ed3a4e5384dd364d5344cd324c5304250841d064150440d02405003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf2 ++
      wordBlock 10 60 0x18050080385e168561484e128461083e0e8360c82e0a8260881e068160480e02805fa7e5f87ddf67d5f47cdf27c5f07bdee7b5ec6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae67d9e ++
      wordBlock 10 60 0x32cc7310c32e4b22c4b32d0af2c0521405113c4e1304d114421003b10c410f83d0fc3c0e846110370e03614c541284b12447120390d41303c0902c0a05011040120380d030070100000408 ++
      wordBlock 10 60 0x4b52c4ad2a4a51b4691845d0e43d114410a4490b4310d36cda360d435cd5358d9348d1330d3340ce334cf384e3388df380dd378dc318c5300bf2e8c1308be2f0bb2f4b52e0b72d8c8328c9 ++
      wordBlock 10 60 0x779dc6a5aa6ada76a1ad6b1a6695a468da2685a06358c6459063d8e6218961d86605805ed8b629856118260d7f5f17e5f57a4752849924489204851f49d2548d1e4711945113459154bd2e ++
      wordBlock 10 60 0x200300807000010140692e4a9224791a44916498fa3d90e42906408fe3b8f23a8e6378e2368d6007fdfe7f1fd7edf17c1ef7b9ec7b5f47c9f37a1e7789e0795e4799e3785df7ade97a9dd ++
      wordBlock 10 60 0x270a428ca2294a126498280962549424c9225c812007f1f87d1f07b2408923c88238872348b2308a21891214781e879210831d8771d4741cc821c80f0500c0380d04c0b028090441004804 ++
      wordBlock 10 60 0x5414f5996459563589605854c52d5f579475214a525425194550d44348d134ccf340cd338cc38ce2370e137cdd378e0360db368d7350d6354d927c9e2b8ad298ac2aca929ca82a89b2749a ++
      wordBlock 10 60 0x76dd9769ce735cc719c7721c5711cb729c96fdc0705be70dc263d8e6358c645905c1715bd6e5e5785b5765dd6c5ad6a5a5745cd725d5685755c55d5a5555655153565525615156d675394d ++
      wordBlock 10 48 0x896248a2298aa2689e238d23388a1f8822187a2e8c22f8b6328b2318ae1d8721b8661a861ee7b1ed7d1f37c9f17bdf0761d7745d0759d4755d3749cf).toArray

theorem row3080_length : List.length BetaIrreducible31Expanded.m3080.bad = 708 := by decide +kernel

theorem row3080_window0 : Scalars.locatedWindow BetaIrreducible31Expanded.m3080.bad beta1betaModes.m3080.bad row3080_addresses 0 100 = true := by decide +kernel

theorem row3080_window1 : Scalars.locatedWindow BetaIrreducible31Expanded.m3080.bad beta1betaModes.m3080.bad row3080_addresses 100 100 = true := by decide +kernel

theorem row3080_window2 : Scalars.locatedWindow BetaIrreducible31Expanded.m3080.bad beta1betaModes.m3080.bad row3080_addresses 200 87 = true := by decide +kernel

theorem row3080_window3 : Scalars.locatedWindow BetaIrreducible31Expanded.m3080.bad beta1betaModes.m3080.bad row3080_addresses 287 70 = true := by decide +kernel

theorem row3080_window4 : Scalars.locatedWindow BetaIrreducible31Expanded.m3080.bad beta1betaModes.m3080.bad row3080_addresses 357 59 = true := by decide +kernel

theorem row3080_window5 : Scalars.locatedWindow BetaIrreducible31Expanded.m3080.bad beta1betaModes.m3080.bad row3080_addresses 416 53 = true := by decide +kernel

theorem row3080_window6 : Scalars.locatedWindow BetaIrreducible31Expanded.m3080.bad beta1betaModes.m3080.bad row3080_addresses 469 48 = true := by decide +kernel

theorem row3080_window7 : Scalars.locatedWindow BetaIrreducible31Expanded.m3080.bad beta1betaModes.m3080.bad row3080_addresses 517 44 = true := by decide +kernel

theorem row3080_window8 : Scalars.locatedWindow BetaIrreducible31Expanded.m3080.bad beta1betaModes.m3080.bad row3080_addresses 561 41 = true := by decide +kernel

theorem row3080_window9 : Scalars.locatedWindow BetaIrreducible31Expanded.m3080.bad beta1betaModes.m3080.bad row3080_addresses 602 39 = true := by decide +kernel

theorem row3080_window10 : Scalars.locatedWindow BetaIrreducible31Expanded.m3080.bad beta1betaModes.m3080.bad row3080_addresses 641 36 = true := by decide +kernel

theorem row3080_window11 : Scalars.locatedWindow BetaIrreducible31Expanded.m3080.bad beta1betaModes.m3080.bad row3080_addresses 677 31 = true := by decide +kernel

theorem row3080 : Scalars.Receipt GateBits.models[3]! 3080 beta1betaModes.m3080.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible31Modes.m3080) (expanded := BetaIrreducible31Expanded.m3080.bad)
    (ids := BetaPrefixes.p33) (addresses := row3080_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible31Book.complete3080
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3080_window0 row3080_window1) row3080_window2) row3080_window3) row3080_window4) row3080_window5) row3080_window6) row3080_window7) row3080_window8) row3080_window9) row3080_window10) row3080_window11); rw [row3080_length]; exact h))

def row3082_addresses : Array Nat := (wordBlock 10 60 0x104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c1203c0e0340c02c0a0240801c0600400 ++
      wordBlock 10 60 0x5194551143509415013e4cd324c5304bca428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1144410c42 ++
      wordBlock 10 60 0x64d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a56547 ++
      wordBlock 10 60 0xa7a9da729ba6a99a6297a5a95a528aa2688a1e86a1684a0e829c26f9ba6d98e629866097e5e9765c96e4e9364c92e4a925e478de2785e077dde775dc76dda765d875dd6755d474dd274594 ++
      wordBlock 10 60 0x1d0731c86d1b86f1c4701986418c651b0681ac6a1a467184601885f1404f120471185e1745c16c591685815c54148511585514c4d1304b1284913810028090380d0300b01c060200300a9f ++
      wordBlock 10 60 0x55d5354955551514fd3c4ed3d4e53a49d264811f4791d4711b46919461174591444d124452e4b52c4ad2a4a5284952448d22485154410f4310b43507419054110e42909420781e4771d875 ++
      wordBlock 10 60 0x6f9c06f5b86ddb36c9b66d5b46c5ad6b1cf739d0735cc72dca725c871dc6711c570dc26f1bb6e9b96b9b06bdab6a9a86a5a669da3689a16819f6659c66d9a65596695a46799d6619756156 ++
      wordBlock 10 60 0xafab9adeb6af6bcaeebaae2b5a4e92a4690a3a8da3e8ca2e81a027e9fe6c9ae6a9a6689966799a649525394a5193e509224291e4391a45912418fa408fe3a8e6358f63b8f2388de36705bf ++
      wordBlock 10 60 0x32cca324c7320c6314d835cd6354c4304c02fcc230cd3348d42f8ad2b0bd2f0ab2e4b82dcb62d4b42ccb22ecb12c0af2b8ba2a8a92a0a7298a50440c02c0a0240e034060200701404b02bf ++
      wordBlock 10 60 0x5354c5294b525484d9384dd354d0f03bd03405023ecfa400ff3f8fd3f0f93b8ec3aced3ccf23e0f73d8f53d0ea3a4e839ce63c4e5390de374df38ce2384dc380d936cda33cd1340ce334cc ++
      wordBlock 10 60 0x80a058821f86e1a87a1d87219806008621685e158521383e128461082a0c82e0e835ff7f9fd7f207826087edfa7e1f97ddf67b5ec7adea7a5f47cdf27d5e879df17c1e6795ee7bd5053d4e ++
      wordBlock 10 60 0xad2afabaadab2aaaaeb3aa6a8a9ea6a96a4a8ea2a82a19f67c9ea7b9e6789de769d6729d2739c65a9665895e5595a2f8d22e8b22b8aa2d8ce318c23288a29886278a226892238960681203 ++
      wordBlock 10 3 0x2b2ac6b0).toArray

theorem row3082_length : List.length BetaIrreducible24Expanded.m3082.bad = 723 := by decide +kernel

theorem row3082_window0 : Scalars.locatedWindow BetaIrreducible24Expanded.m3082.bad beta1betaModes.m3082.bad row3082_addresses 0 100 = true := by decide +kernel

theorem row3082_window1 : Scalars.locatedWindow BetaIrreducible24Expanded.m3082.bad beta1betaModes.m3082.bad row3082_addresses 100 100 = true := by decide +kernel

theorem row3082_window2 : Scalars.locatedWindow BetaIrreducible24Expanded.m3082.bad beta1betaModes.m3082.bad row3082_addresses 200 87 = true := by decide +kernel

theorem row3082_window3 : Scalars.locatedWindow BetaIrreducible24Expanded.m3082.bad beta1betaModes.m3082.bad row3082_addresses 287 70 = true := by decide +kernel

theorem row3082_window4 : Scalars.locatedWindow BetaIrreducible24Expanded.m3082.bad beta1betaModes.m3082.bad row3082_addresses 357 59 = true := by decide +kernel

theorem row3082_window5 : Scalars.locatedWindow BetaIrreducible24Expanded.m3082.bad beta1betaModes.m3082.bad row3082_addresses 416 53 = true := by decide +kernel

theorem row3082_window6 : Scalars.locatedWindow BetaIrreducible24Expanded.m3082.bad beta1betaModes.m3082.bad row3082_addresses 469 48 = true := by decide +kernel

theorem row3082_window7 : Scalars.locatedWindow BetaIrreducible24Expanded.m3082.bad beta1betaModes.m3082.bad row3082_addresses 517 44 = true := by decide +kernel

theorem row3082_window8 : Scalars.locatedWindow BetaIrreducible24Expanded.m3082.bad beta1betaModes.m3082.bad row3082_addresses 561 41 = true := by decide +kernel

theorem row3082_window9 : Scalars.locatedWindow BetaIrreducible24Expanded.m3082.bad beta1betaModes.m3082.bad row3082_addresses 602 39 = true := by decide +kernel

theorem row3082_window10 : Scalars.locatedWindow BetaIrreducible24Expanded.m3082.bad beta1betaModes.m3082.bad row3082_addresses 641 36 = true := by decide +kernel

theorem row3082_window11 : Scalars.locatedWindow BetaIrreducible24Expanded.m3082.bad beta1betaModes.m3082.bad row3082_addresses 677 35 = true := by decide +kernel

theorem row3082_window12 : Scalars.locatedWindow BetaIrreducible24Expanded.m3082.bad beta1betaModes.m3082.bad row3082_addresses 712 11 = true := by decide +kernel

theorem row3082 : Scalars.Receipt GateBits.models[3]! 3082 beta1betaModes.m3082.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible24Modes.m3082) (expanded := BetaIrreducible24Expanded.m3082.bad)
    (ids := BetaPrefixes.p331) (addresses := row3082_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible24Book.complete3082
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row3082_window0 row3082_window1) row3082_window2) row3082_window3) row3082_window4) row3082_window5) row3082_window6) row3082_window7) row3082_window8) row3082_window9) row3082_window10) row3082_window11) row3082_window12); rw [row3082_length]; exact h))

theorem row3084 : Scalars.Receipt GateBits.models[3]! 3084 beta1betaModes.m3084.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible13Modes.m3084) (expanded := BetaIrreducible13Expanded.m3084.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 7 60 0xb572cd8af0613e78f5cbb74911a74c94e9c284c90e0a1c304972a4c88f1a2c48701fad58ad52950890a03e78b1522407880608080 ++
      wordBlock 7 36 0xa13e756a956951a7326b770d99b568bd83262b8d9a2e64c0d182c509bf7aedb).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible13Book.complete3084
    (by decide +kernel) (by decide +kernel)

end Seven.GateSheet.BetaScalarReceipts53
