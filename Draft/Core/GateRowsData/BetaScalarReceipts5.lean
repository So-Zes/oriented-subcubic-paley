module

public import Draft.Core.GateRowsData.BetaIrreducible20Book
public import Draft.Core.GateRowsData.BetaIrreducible20Expanded
public import Draft.Core.GateRowsData.BetaIrreducible24Book
public import Draft.Core.GateRowsData.BetaIrreducible24Expanded
public import Draft.Core.GateRowsData.BetaIrreducible29Book
public import Draft.Core.GateRowsData.BetaIrreducible29Expanded
public import Draft.Core.GateRowsData.BetaIrreducible9Book
public import Draft.Core.GateRowsData.BetaIrreducible9Expanded
public import Draft.Core.GateRowsData.BetaScalarPrefixes
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateScalarReceipt
public import Draft.Core.GateScalarWindows

@[expose] public section

/-! # Numerical least-prefix receipts for the beta model -/

namespace Seven.GateSheet.BetaScalarReceipts5

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row1057_addresses : Array Nat := (wordBlock 8 60 0x87868584838281807f7e6b6a696867665f5e5d5c5b5a5958573a393837363534333231302f2e2b2a2928271514131211100a09080706050403020100 ++
      wordBlock 8 60 0x8b8c947d7c7b7a7978626160656463575958565554535250514f4e4c4d4b4a2d2c2729282426252123220d0f0e0c0b0403050100029b9a99988a8988 ++
      wordBlock 8 60 0x75746d6c716f6e705857594948474146444543423f403e3d3c3b282729201f1e1d1c1b1a19181716030504000201b0aeadaf97969591928f90938d8e ++
      wordBlock 8 21 0xacaaa9aba7a8a69fa09e9d9ca4a5a3a2a177737276).toArray

theorem row1057_length : List.length BetaIrreducible24Expanded.m1057.bad = 201 := by decide +kernel

theorem row1057_window0 : Scalars.locatedWindow BetaIrreducible24Expanded.m1057.bad beta1betaModes.m1057.bad row1057_addresses 0 100 = true := by decide +kernel

theorem row1057_window1 : Scalars.locatedWindow BetaIrreducible24Expanded.m1057.bad beta1betaModes.m1057.bad row1057_addresses 100 100 = true := by decide +kernel

theorem row1057_window2 : Scalars.locatedWindow BetaIrreducible24Expanded.m1057.bad beta1betaModes.m1057.bad row1057_addresses 200 1 = true := by decide +kernel

theorem row1057 : Scalars.Receipt GateBits.models[3]! 1057 beta1betaModes.m1057.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible24Modes.m1057) (expanded := BetaIrreducible24Expanded.m1057.bad)
    (ids := BetaPrefixes.p33) (addresses := row1057_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible24Book.complete1057
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1057_window0 row1057_window1) row1057_window2); rw [row1057_length]; exact h))

def row1060_addresses : Array Nat := (wordBlock 11 60 0xd21a0338660ca190318620c21802f85e0ba1702d85a0b21602b84508810c210410800e81c83806e0d81a8340660c81883003806c0d01903005c0b01001e0380680c0160280480800e0180280400600800800 ++
      wordBlock 11 60 0x2764e89c93817e2f85e8bc1762e85c8b816e2d85a8b41662c8588b015e2b8568ac1562a8548a814e298528a4146288508a013e2784e89c1362684c89812e2584a8941261d0398720e21c03786e0da1b03586a ++
      wordBlock 11 60 0x30a610c1982302600bf97e2fa5f0bd97a2f25e0bb9762ea5d0b99722e25c0b796e2c2580af95e2ba570ad95a2b2560ab9562a6548a895029e538a694c296528a494828e518a2944286508a094027e4f89e93c ++
      wordBlock 11 60 0x4ae9592aa544a694928a5049e93926a4c49692924a4348490118a3044a89111a224428810fa1e43a870d19a2342680cf99e33a670cd99a332660cb99632a650c9992322640c798e31a630c598a312620c3986 ++
      wordBlock 11 60 0x578aed5d2b9570add5b2b5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a1540a7d4f29d538a6d38a704de9b936a6c4d69a934a684ce99932a644c698930a604be9792ea5c4b69692ca58 ++
      wordBlock 11 60 0x71ae31c5b8a712e21c3b8670ae11c1b82702e01bfb7e6fadf1bdb7a6f2de1bbb766eadd1b9b726e2dc1b7b6e6dadb1b5b6a6d2da1b3b666b6d69acb586aeb2d652c9590b1d632c5588b0d612c1580afd5f2bd ++
      wordBlock 11 60 0x6a0d01702d0540bc1602b0520440a81402404c0280400e018008000060080580a012021f53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8e81cfb9e73ae71cdb9a732e61cbb9672ae51c9b92722e41c7b8e ++
      wordBlock 11 60 0x24e4948e1142244448811321e4388611622a4348588f118224440871222484808d11c22c4508510c210410830fc1fc3e87c0f62044007a0f21dc3a8760f01442a0560aa14c2903c0760fc1f03d0660c818830 ++
      wordBlock 11 60 0x2c6588aa94a292534a614b282514a21432844ec9e93c29e538a91512a0518a414727c5009f9382744e49a93626e4cc9a1312644c09792e25a4ac9612a2524a08d91a2324608b9262484889192123c4808f91d ++
      wordBlock 11 60 0x42e85909a114368690ca1842a851092104108350620b41482503a0040880d012013f67e8fe1f53e87b4f61ef3dc7f8ff9fd3f27e0fb9f63e47ccf89f03d079cf31eb3d47a4b596a2d25a0b39662da5b0b2964 ++
      wordBlock 11 60 0x534a654ba9852ca5549a94518a0d46a8b512a214528650ea15422824f89e93ba794f09f53da764e49cd3aa74524a4547a8e5209fd40a804fc92123a4147e8f916a2c4568bd172294508a913a2641c83d02a06 ++
      wordBlock 11 60 0x75ae95d33a4744e85b2b636c8d89b0b516a4d2da5346684d11a1b456a6d51ab35569ad41a7b4e698d25a4347672ce19db3a664cc59832f65ccb59632b64cd05a033f67ccf59e33566ecd99a333650c9d95329 ++
      wordBlock 11 60 0x8770fe2043e87b0e21bbd97b0f59ebbd47aaf4de83cf79cf31e6bdb7b4f49e8bc9790f15e23be77aef1e5bca78ef19e1bc2782efde03bb774ee5da3b5762ec9d7bb0766eb1d5baa752ea1d3ba3770edddb3ae ++
      wordBlock 11 60 0x196324640c518831c630c018430c6085009813c2704d09611c230480941241883006a0d01983204e0981282804808c1101d0400840f81e006008008000120200580a00a010038068851061d43986d0d621c3c ++
      wordBlock 11 60 0x20c414820f01de3c878903200408808ff1da3b0758ee1d43f87d0f91f63e07b8f61e83d47e8fc1e6384728e41c6380710e91be3a0738e61bc35c6e8d61aa3506d8da1b8348698d81b233c680d119a338660ca ++
      wordBlock 11 60 0x38e714dc9b73706d8e19c4384704d81b53686c4d99b235c6b4d61ab3546a4d41af34e698d21a52a850ca114128a510a814f29c548a893f27c500a614b294524a693c2764f4a39462904e49c13a21442084907 ++
      wordBlock 11 60 0x5c4b85702ce59eb356624548c9111ea3c4688e11ba3646a8ed1d2334728c8f21e539e740ee9dc3c676cf11e13c077ced1d93bc760e99d23ae758ea9d43a2728e71cd39872cdf9be380724e41bd3786ecdd1c6 ++
      wordBlock 11 60 0x5f8bed87b10618c2d8530961ac397d30560ec1982303610be17caf75ecbd5802ff604c05772ed5e6bd1792f15debc16e2df5bcb696dad95b0b556bad65a8b75752ec5ceba5742eb5ccb95692d35a0b45722e3 ++
      wordBlock 11 60 0x82d0660d41882f0320740d7ecfd5f9bf47e4fc5f8402802ff9fec007fefbdfd3fc7f6fb9f6bf87f2fddf5bec6b8d7db035d6bcc718db25648c658d31862cc5d91b20644c858ab14624c4589b1e63ac7d7f2fd ++
      wordBlock 11 42 0x217c2e8690ce16c2c86509a15c2a85309e144318610260540880f02e0340584309212c2384507e104038090520ac1d83d04609c1283707207c10).toArray

theorem row1060_length : List.length BetaIrreducible29Expanded.m1060.bad = 1182 := by decide +kernel

theorem row1060_window0 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 0 100 = true := by decide +kernel

theorem row1060_window1 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 100 100 = true := by decide +kernel

theorem row1060_window2 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 200 87 = true := by decide +kernel

theorem row1060_window3 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 287 70 = true := by decide +kernel

theorem row1060_window4 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 357 59 = true := by decide +kernel

theorem row1060_window5 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 416 53 = true := by decide +kernel

theorem row1060_window6 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 469 48 = true := by decide +kernel

theorem row1060_window7 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 517 44 = true := by decide +kernel

theorem row1060_window8 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 561 41 = true := by decide +kernel

theorem row1060_window9 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 602 39 = true := by decide +kernel

theorem row1060_window10 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 641 36 = true := by decide +kernel

theorem row1060_window11 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 677 35 = true := by decide +kernel

theorem row1060_window12 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 712 33 = true := by decide +kernel

theorem row1060_window13 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 745 32 = true := by decide +kernel

theorem row1060_window14 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 777 30 = true := by decide +kernel

theorem row1060_window15 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 807 29 = true := by decide +kernel

theorem row1060_window16 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 836 28 = true := by decide +kernel

theorem row1060_window17 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 864 28 = true := by decide +kernel

theorem row1060_window18 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 892 27 = true := by decide +kernel

theorem row1060_window19 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 919 26 = true := by decide +kernel

theorem row1060_window20 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 945 25 = true := by decide +kernel

theorem row1060_window21 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 970 25 = true := by decide +kernel

theorem row1060_window22 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 995 24 = true := by decide +kernel

theorem row1060_window23 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 1019 23 = true := by decide +kernel

theorem row1060_window24 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 1042 23 = true := by decide +kernel

theorem row1060_window25 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 1065 22 = true := by decide +kernel

theorem row1060_window26 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 1087 22 = true := by decide +kernel

theorem row1060_window27 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 1109 22 = true := by decide +kernel

theorem row1060_window28 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 1131 21 = true := by decide +kernel

theorem row1060_window29 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 1152 21 = true := by decide +kernel

theorem row1060_window30 : Scalars.locatedWindow BetaIrreducible29Expanded.m1060.bad beta1betaModes.m1060.bad row1060_addresses 1173 9 = true := by decide +kernel

theorem row1060 : Scalars.Receipt GateBits.models[3]! 1060 beta1betaModes.m1060.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible29Modes.m1060) (expanded := BetaIrreducible29Expanded.m1060.bad)
    (ids := BetaPrefixes.p331) (addresses := row1060_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p331 BetaIrreducible29Book.complete1060
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1060_window0 row1060_window1) row1060_window2) row1060_window3) row1060_window4) row1060_window5) row1060_window6) row1060_window7) row1060_window8) row1060_window9) row1060_window10) row1060_window11) row1060_window12) row1060_window13) row1060_window14) row1060_window15) row1060_window16) row1060_window17) row1060_window18) row1060_window19) row1060_window20) row1060_window21) row1060_window22) row1060_window23) row1060_window24) row1060_window25) row1060_window26) row1060_window27) row1060_window28) row1060_window29) row1060_window30); rw [row1060_length]; exact h))

theorem row1063 : Scalars.Receipt GateBits.models[3]! 1063 beta1betaModes.m1063.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible20Modes.m1063) (expanded := BetaIrreducible20Expanded.m1063.bad)
    (ids := BetaPrefixes.p33) (addresses := (wordBlock 6 54 0xa248e28607d434c38b103140081a6695c6da65340f4470c51010029de7585d65522892061440c2040).toArray)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible20Book.complete1063
    (by decide +kernel) (by decide +kernel)

def row1065_addresses : Array Nat := (wordBlock 9 60 0x40a00fe7e3e9f0f64723114884321104803f1f0f4783b1d0e470241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018080200 ++
      wordBlock 9 60 0x90c81d0e773395c8e371385c0df6f375b8db6d36582c05faf97abc5dae972b85bad96ab459ac962b057ab95aac55aa952a853a994a954a24d248a44a210e8642a110682 ++
      wordBlock 9 60 0x389b4d86b399c8e06f370dc6c341a8c86631178c05a2e160a856291409c4c250803c220c07034060200800160a040240e06020166d359a4b2572a94ca24f2692c924722 ++
      wordBlock 9 60 0x8c45e23106a34da4d168361aed66ab3d98cb653258cc762b1186ce66b2184a853a994aaa54a9146a1512411e914622d1c8d40204fe7e4120cf67d3e1e4f4783b9d8ea74 ++
      wordBlock 9 60 0x2a168a652281449e4a259249c4d261201e1108034180e038180805018080001058281208a1d0a833299cc65d2d984be49229049647218ec723f1e8dc6a2d158a44e2519 ++
      wordBlock 9 60 0x763b5d6ea7a3d5e6f1793c1dee9772994aaa54aa14ea04fa753c9b4d27132984ba58fc7f4120d02803e1ecfa683499ccc65321a8c65d2f170c45b30980be592c158ae55 ++
      wordBlock 9 42 0x2813f9f4f6793b9bcea73389149643249048e190b87c3a150d8242611038141e0d0580c01f6fa7cbe1eeff7f3f5f8f6).toArray

theorem row1065_length : List.length BetaIrreducible9Expanded.m1065.bad = 402 := by decide +kernel

theorem row1065_window0 : Scalars.locatedWindow BetaIrreducible9Expanded.m1065.bad beta1betaModes.m1065.bad row1065_addresses 0 100 = true := by decide +kernel

theorem row1065_window1 : Scalars.locatedWindow BetaIrreducible9Expanded.m1065.bad beta1betaModes.m1065.bad row1065_addresses 100 100 = true := by decide +kernel

theorem row1065_window2 : Scalars.locatedWindow BetaIrreducible9Expanded.m1065.bad beta1betaModes.m1065.bad row1065_addresses 200 87 = true := by decide +kernel

theorem row1065_window3 : Scalars.locatedWindow BetaIrreducible9Expanded.m1065.bad beta1betaModes.m1065.bad row1065_addresses 287 70 = true := by decide +kernel

theorem row1065_window4 : Scalars.locatedWindow BetaIrreducible9Expanded.m1065.bad beta1betaModes.m1065.bad row1065_addresses 357 45 = true := by decide +kernel

theorem row1065 : Scalars.Receipt GateBits.models[3]! 1065 beta1betaModes.m1065.bad :=
  Scalars.receipt (m := GateBits.models[3]!) (r := BetaIrreducible9Modes.m1065) (expanded := BetaIrreducible9Expanded.m1065.bad)
    (ids := BetaPrefixes.p33) (addresses := row1065_addresses)
    (by decide +kernel) (by decide +kernel) BetaScalarPrefixes.p33 BetaIrreducible9Book.complete1065
    (by decide +kernel) (Scalars.located_of_windows (by have h := (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join (Scalars.locatedWindow_join row1065_window0 row1065_window1) row1065_window2) row1065_window3) row1065_window4); rw [row1065_length]; exact h))

end Seven.GateSheet.BetaScalarReceipts5
