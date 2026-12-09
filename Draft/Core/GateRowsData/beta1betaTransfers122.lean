module

public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers122

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3650_addresses : Array Nat := (wordBlock 11 60 0x420808610d21cc21df3bd03e0780e81c0360680c81802e059f73ed80b0120181502804c0901102003c0716501a030b196460eda5b400b01467c0480833c6758300700cca9949a000a010b300300443c00800 ++
      wordBlock 11 60 0x30c614c2183784f05e03bf304605b8b7008a110c017f0861082084007e0f81e83c728e541d83a7e2fc1f78390700dc1b0350680cc190310600bc17391726e481682c0560aa03c060520a01382604a09011822 ++
      wordBlock 11 60 0xaa1502985272ee58b496a0a2140ba974700dfdbf1732e4e09c0b7d6f813c271716f6de82684c2e05bcb716d658cac2584a092121bcb7873ae70b41676eadd1bbb762d85acc418708e119b9b72736e685c8ba ++
      wordBlock 11 60 0x29ef5decbd82a4545e9bd40be178a73d57accbd981482921742e3d17a4fe5fc0da1b6530a594a29a518a3bd079e16c2d32d65c510a28590b05f8be97c0ae159b7b6e6dadb1ccb982f65e8bc9782ee5d9b5b6a ++
      wordBlock 11 60 0x66655d993310da1b0a1143280505c23830d61a89d93c27a1a4343cb798f35e73f77ec4f89f9392744dc9c3c979419c33110222f21e3bf57e8f0de23c678a194320630c4fcdf91122261843013526cf69ed950 ++
      wordBlock 11 60 0x22ace49812f31ae99d2ba4620c3ca992e25a4b19c38c7164a09498c714e89d1b0e61a4a8959592b4628c5b0c740e8585b0a61249092923244625c4b8870e49893b3766ccd4388700de1b8901212b04788fb34 ++
      wordBlock 11 60 0x67ed019f33d720e3c768ec0f61e9f0be01d03ac750e92644c5c738d1ce398728e40f21e19db3c0ee1d88d11b320e79cf91c23a5588b11770ce148c11931e3746e1552a8ce8c73a874ec49888750e81cc39114 ++
      wordBlock 11 60 0x32821c4308510838c710e11c0ea9d488310437c6f3536a4d45a80fb1f43e4408807baf707c0f71ec3d47a0f369ed39a5b4a692d35a60f21e23bc780ee690d1c3f87e68cd15a1b440fa1f1f1be2324645a1341 ++
      wordBlock 11 60 0x6ac3546a0cf19c40df23e519a330648c832cd55aa0cb194d75ae3b4204c598abb318e31880beb7d8fa8628c4186c5189995760ec9d888f11c234460c2182671d73af75aeb0600bf33622c45089110f7def193 ++
      wordBlock 11 60 0x63cc75b23636c425c4b095128284501076bed784f89e20cd85b00bc176400cd1991262484889017c2f5ac8fe1fad6dad3ab1b23607fbe87d2c718d8d71ac65ccc31a7ccf9c698d21a23407e319630c5dac357 ++
      wordBlock 11 60 0x20aed5db0b4166d9c580af2c0ffe000ae15a2b1ff32664a410af93326842c85366778eec558aa2bcc91918a9150424843ba2ba571febfc644294520a314456dfd3fb642c818fbb9770edc538a664eca1b2962 ++
      wordBlock 11 60 0x567182309e53c90760e43286678cf12be57f3626b9e13c135a6aa714e535269abc57b06e0d45d8b92023faba57691922c5b8b51622ca44486ae15cae75cc26c4d0991302744e0b816e5845b0b5805004590b1 ++
      wordBlock 11 60 0x8ab1f23dca99512ae554508a329e532b456b296524e09be8f91ec3686e7acf547a8f328e5124a493286501e93d092123c9f93cc158241f83d0d21a9e63cf18a31c648cb3766e4db9bd17a2fcda9b32764e2b2 ++
      wordBlock 11 60 0x8ccbc979aee5df2ca59af05e3205762ed5d4bad602c19772e927a524a2941742e9602c02434308633a273c7e8fa905214b095f2ba58ce69cb39271cad95938a70a4047f15e2b1df3bd086102b656f14e2a452 ++
      wordBlock 11 60 0x9792f5662cd590b1d632c9594b2e37c705c4b8d702e1846b796fadc5bab696dc223da7b2424855f4bee5c4b98750ed7f2fd5f8bfcd11a190520d7c2f996f2da5acb48710e57b2f78d092d2724d498bd17ac67 ++
      wordBlock 11 60 0x534a6d4c29952ca5d48a9252aa4d4a409810a3d4828d51c7d4fa1a634a7b8f7a544a71b63742784cb616cc8a912b556a2d75ac690d1c698d51ae3648890f096122d25a6b4168c8c9172f9622c3584b15672cf ++
      wordBlock 11 60 0x3e67c945a8c512a2943a8881b0323947150aa18f89f0506a1140a824fea00fc9f898930e614c197f3013ea7e4e69d13da7c91b2393ca7a4ea9d93ba7853ca7e1f43f3ee7d9522a5544a8d502a18170294e29d ++
      wordBlock 11 60 0x91f2412ca5a4aa958ff2014007fd2ba5854ca9e224454de9c265ccc8550ad3626b4dc9b4d41a788510d34a6a995326644c74ce9a2144294ca99a62cc64c699220a614c497d3044788c9752f4408790f63a473 ++
      wordBlock 11 60 0x44f2564a22444aaa955c1182124e492204428790faa855288911a1c43ab9172ccd99c8690dc2c85a8650c21642e8550a212426ac158c0f81c83d0720d41882905a10422ab9579aa353244fd1fd3f87ed2da5c ++
      wordBlock 11 60 0x93125a4b9bf37c6f4de1bb3746e60ac1436c6d4dc1b73686cd8130389f138d91b14708dcd61ab89913504a08558ab62444940e81a25c4a40881501a024648c51822f45d04e0922d4588ad1542e85e8a114a26 ++
      wordBlock 11 57 0x1b035e6b8d69dd3b88d91ac778f0764ec1db3b534a68c1983074ce91d53a88d119cd099e75ceb1d13a073ce723c4771d63b1cb394734e641782c70ce11c5388724e41c738c704e023a47326e4d499).toArray

theorem row3650_length : List.length alpha1betaModes.m1341.bad = 1257 := by decide +kernel

theorem row3650_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 0 100 = true := by decide +kernel

theorem row3650_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 100 100 = true := by decide +kernel

theorem row3650_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 200 87 = true := by decide +kernel

theorem row3650_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 287 70 = true := by decide +kernel

theorem row3650_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 357 59 = true := by decide +kernel

theorem row3650_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 416 53 = true := by decide +kernel

theorem row3650_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 469 48 = true := by decide +kernel

theorem row3650_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 517 44 = true := by decide +kernel

theorem row3650_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 561 41 = true := by decide +kernel

theorem row3650_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 602 39 = true := by decide +kernel

theorem row3650_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 641 36 = true := by decide +kernel

theorem row3650_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 677 35 = true := by decide +kernel

theorem row3650_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 712 33 = true := by decide +kernel

theorem row3650_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 745 32 = true := by decide +kernel

theorem row3650_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 777 30 = true := by decide +kernel

theorem row3650_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 807 29 = true := by decide +kernel

theorem row3650_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 836 28 = true := by decide +kernel

theorem row3650_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 864 28 = true := by decide +kernel

theorem row3650_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 892 27 = true := by decide +kernel

theorem row3650_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 919 26 = true := by decide +kernel

theorem row3650_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 945 25 = true := by decide +kernel

theorem row3650_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 970 25 = true := by decide +kernel

theorem row3650_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 995 24 = true := by decide +kernel

theorem row3650_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 1019 23 = true := by decide +kernel

theorem row3650_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 1042 23 = true := by decide +kernel

theorem row3650_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 1065 22 = true := by decide +kernel

theorem row3650_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 1087 22 = true := by decide +kernel

theorem row3650_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 1109 22 = true := by decide +kernel

theorem row3650_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 1131 21 = true := by decide +kernel

theorem row3650_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 1152 21 = true := by decide +kernel

theorem row3650_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 1173 20 = true := by decide +kernel

theorem row3650_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 1193 20 = true := by decide +kernel

theorem row3650_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 1213 20 = true := by decide +kernel

theorem row3650_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 1233 19 = true := by decide +kernel

theorem row3650_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1341).kinds (stencil GateBits.models[3]! 3650).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad row3650_addresses 1252 5 = true := by decide +kernel

theorem row3650 : Transfer.Receipt (stencil GateBits.models[1]! 1341) (stencil GateBits.models[3]! 3650)
    alpha1betaModes.m1341.bad beta1betaModes.m3650.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩,row3650_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3650_window0 row3650_window1) row3650_window2) row3650_window3) row3650_window4) row3650_window5) row3650_window6) row3650_window7) row3650_window8) row3650_window9) row3650_window10) row3650_window11) row3650_window12) row3650_window13) row3650_window14) row3650_window15) row3650_window16) row3650_window17) row3650_window18) row3650_window19) row3650_window20) row3650_window21) row3650_window22) row3650_window23) row3650_window24) row3650_window25) row3650_window26) row3650_window27) row3650_window28) row3650_window29) row3650_window30) row3650_window31) row3650_window32) row3650_window33) row3650_window34)
  rw [row3650_length]
  exact h

end Seven.GateSheet.beta1betaTransfers122
