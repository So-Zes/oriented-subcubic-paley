module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers97

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3164_addresses : Array Nat := (wordBlock 11 60 0x75ee49ca3a2760ec5c83bb734e81d5380726e31e0bbc77aec9d9bb4736e85d6bbe72ce8dd23a574ce9dcfbb877ee71ceb8975ce29c5b8d73cf11c738f70ee45bfb8172eed5c138478ae15c337e752eb1cabc3 ++
      wordBlock 11 60 0x820f95f23e67cef21eebde7b8f85f53d47c4f1de83ce7a2f4de93cf7daf35edbec7e0fc5f93ee7acf5decbd57bef61ed3c9794f19f03cb7def31f9bf47c6fa1f4beb780e0dcc399784eddc43ab772ee9db3a8 ++
      wordBlock 11 60 0x8570fa1fc628d71b225c3387b14a184348b316a0640b81d035fb40380300a0941a80f02600406846fe60ec208450860f41f82d0660a4157eafddfc404836ff9ffbfa7f90160bc1882707208bfd7f70220540f ++
      wordBlock 11 60 0x85f0ca154278ad17618c638c9196334288af16222c4688f1222644d89d13e1242588910a21c5e8bf0a61646d8dd1be3842d8a71522ac5b86f0e21cc3a85d0d62e4618d31aa2845184d10220c3689312a1dc3c ++
      wordBlock 11 60 0x9a929258cb99552c2614e19913264849292926e4d49c93b1ce4ac9692f22247c7291522e44c8c91d2363c47f90b202414838fd1e63dc7d9311c63a4759331de4248690f1da40c7a8f927a4fc9192718233c68 ++
      wordBlock 11 60 0x9412865e4bd97d2fe754eb9d932e664b49c1362674cd99f3426ccb59bf316634da96d2de6acd69bd2ca59cba97730e654d19a538a71ca597128a604c19592b66dcae95f37255cdd94d29e544a998f3a274cd3 ++
      wordBlock 11 60 0xa3b47a84509a153de7c517a3146677d1fa414a695506a0f44a7cd04a0b3ea90d2ba594be98531a654da784f19f73ce7a4fca1b43a87d11a274de86514a353ca7fd10a454b697538a7328e6bcc49c9396734e7 ++
      wordBlock 11 60 0x2103cc8990a216434809022244307f90020a4188710f22040c7d0fb1f83f4848fe1dc3ac760ed1d439c740e91e43bc780f19eb4ce8acfea474927b4fda2d49693527a514d29ad0ba01406815039db3ba8dd1c ++
      wordBlock 11 60 0x2724e8ad93829c55ca5951298568a914028250c9b9462764f0949202384849512824c49c8a9322284c0919342664688d91d23c47c8b12424a4c48b9182324ac9612d25c4bc911071f03e47b0f71ea3d088904 ++
      wordBlock 11 60 0x33c67cd11a32c8580b09622bc5f0b91632be5e8b996d2ea5d8b596c2f65c0bb97d2fc594b31682ce5e0bc96a2dc5bcb89742d253c9f94a26c540aa9532a84f49f14426a570ac15d28e564a41492ac514a114d ++
      wordBlock 11 60 0x37e708e39aa3906d8dc9c9376734e51b139c6ace01cb36470cdb9b83746f4df18432c670ca9a733466cd0193328604c498a31a638c798232060cd297f324660c298b318618cc99d34261cd3188322690c0197 ++
      wordBlock 11 60 0x3f6774f91e43c6794f31e73fc800ef9e13a47ccfc9fa3a87f0ec1da3c0788f41e93d67b0f71ea3fe804f6a084127bcec9db3b875ce99d53ac744d79b336873ce09bc3a06a0e61c43606d4e29c63526b0d69ae ++
      wordBlock 11 60 0x4a082905a1a41c91d2424448a8450ba1843286d19a1c43c87d2321649884912a2e4688d52024144284d1322745e8d92124342888911a204588b50623e47e77901204406815032073e07f4fa1f63ee7e0fa9f1 ++
      wordBlock 11 60 0x4fc9612ca554ac98143a9652ea614ca614fea0140a884cc99d342694de98d382574ca9c5492934f89f52a25e4da92924a3747083d122314648e91ca3b47a8f10aa4b43a8411820d4528a115a2a49e93527251 ++
      wordBlock 11 60 0x554a8955ac0548a955329a53aa79502b5570ae55f29f566b1162ac657e9b9352905229ad3625c4baa092d283508a2545a8d51ea39462644b69c93a2734ec9d53ca784f49ed292534c4a154328a528a553ba5f ++
      wordBlock 11 60 0x622bbd732f15f2c15832d35ecbdd68301604b556b2e35aeb6172315612c29872e55f0c0d82307610add5b2ac55ab0961aaf560ac5592a7576b2163ac9594b2d4e2ba578af54daa355ca8560acc59aaa15a2a9 ++
      wordBlock 11 60 0x644cb59e32b668ce19cb47682d0994b2a62cc618cb43690b8968b14616b7d893135f4bed8630d5e0bf57e2fe600bfd762e05c2bcd792f45eab3967ada5b6b716eade5d2bb987ad25ceba1752eb5a8b6576b10 ++
      wordBlock 11 60 0x69edcda83796f8df5b6b6e6b8d7db7b616e0d5db1b646cad99b3b5d6bcd29a6b4e6b0cc999b1d688cf597b4568cc699033e67ecc59833666ece99db1764cc9193b2864ad0196323636cb98e31e66ac7da4b21 ++
      wordBlock 11 60 0x800bc1e80d02c038078030080140c0170320180d01b03a01c0a0150200300e0110240280580202602004800002d81a9b726e2d65ad3746eade9bdb4c6d2da1b536b6d8dd9bbb52696d55aa3626f0d6da8b56 ++
      wordBlock 11 60 0xbe1803285e08e190288620841482e0500b416c2504b09c13c2c0460ba18c2c8610ac1142b8330680ac1b03a04c0941602d03e0801703b0781041c03903c0a81f83007c0c41a8320460901382805208411037 ++
      wordBlock 11 60 0x11225c5309810e2784f8a01422444809412a22c4d88c138274518a70d41a4408770f0210330750ec1f0340670e01c4378720fc1fc400730f41ec3606b0dc1b43e8740f220c410540a61202484c09a15421844 ++
      wordBlock 11 60 0x1cc37c650cd19c34c6a0d61963306a8e41c62ec600c115c2bc550be1702a4588b017e2ac560b91742b4598b416c308618c418a2c85a8b718e3185e8bc10c2144788e12424c4c89a14a234540a41442204b08a ++
      wordBlock 11 18 0x640e519e3406b8d81c43646d0c91a2348708e01b63706e8de).toArray

theorem row3164_length : List.length beta1betaModes.m1110.bad = 1338 := by decide +kernel

theorem row3164_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 0 100 = true := by decide +kernel

theorem row3164_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 100 100 = true := by decide +kernel

theorem row3164_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 200 87 = true := by decide +kernel

theorem row3164_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 287 70 = true := by decide +kernel

theorem row3164_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 357 59 = true := by decide +kernel

theorem row3164_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 416 53 = true := by decide +kernel

theorem row3164_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 469 48 = true := by decide +kernel

theorem row3164_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 517 44 = true := by decide +kernel

theorem row3164_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 561 41 = true := by decide +kernel

theorem row3164_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 602 39 = true := by decide +kernel

theorem row3164_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 641 36 = true := by decide +kernel

theorem row3164_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 677 35 = true := by decide +kernel

theorem row3164_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 712 33 = true := by decide +kernel

theorem row3164_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 745 32 = true := by decide +kernel

theorem row3164_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 777 30 = true := by decide +kernel

theorem row3164_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 807 29 = true := by decide +kernel

theorem row3164_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 836 28 = true := by decide +kernel

theorem row3164_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 864 28 = true := by decide +kernel

theorem row3164_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 892 27 = true := by decide +kernel

theorem row3164_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 919 26 = true := by decide +kernel

theorem row3164_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 945 25 = true := by decide +kernel

theorem row3164_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 970 25 = true := by decide +kernel

theorem row3164_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 995 24 = true := by decide +kernel

theorem row3164_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 1019 23 = true := by decide +kernel

theorem row3164_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 1042 23 = true := by decide +kernel

theorem row3164_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 1065 22 = true := by decide +kernel

theorem row3164_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 1087 22 = true := by decide +kernel

theorem row3164_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 1109 22 = true := by decide +kernel

theorem row3164_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 1131 21 = true := by decide +kernel

theorem row3164_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 1152 21 = true := by decide +kernel

theorem row3164_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 1173 20 = true := by decide +kernel

theorem row3164_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 1193 20 = true := by decide +kernel

theorem row3164_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 1213 20 = true := by decide +kernel

theorem row3164_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 1233 19 = true := by decide +kernel

theorem row3164_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 1252 19 = true := by decide +kernel

theorem row3164_window35 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 1271 19 = true := by decide +kernel

theorem row3164_window36 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 1290 19 = true := by decide +kernel

theorem row3164_window37 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 1309 18 = true := by decide +kernel

theorem row3164_window38 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1110).kinds (stencil GateBits.models[3]! 3164).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad row3164_addresses 1327 11 = true := by decide +kernel

theorem row3164 : Transfer.Receipt (stencil GateBits.models[3]! 1110) (stencil GateBits.models[3]! 3164)
    beta1betaModes.m1110.bad beta1betaModes.m3164.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3164_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3164_window0 row3164_window1) row3164_window2) row3164_window3) row3164_window4) row3164_window5) row3164_window6) row3164_window7) row3164_window8) row3164_window9) row3164_window10) row3164_window11) row3164_window12) row3164_window13) row3164_window14) row3164_window15) row3164_window16) row3164_window17) row3164_window18) row3164_window19) row3164_window20) row3164_window21) row3164_window22) row3164_window23) row3164_window24) row3164_window25) row3164_window26) row3164_window27) row3164_window28) row3164_window29) row3164_window30) row3164_window31) row3164_window32) row3164_window33) row3164_window34) row3164_window35) row3164_window36) row3164_window37) row3164_window38)
  rw [row3164_length]
  exact h

def row3169_addresses : Array Nat := (wordBlock 9 60 0xa55127b289349e4b29974be592d95492571b8e46a3b1f8cc8243238c48a3d008341df501813f1f7087ec0e2b0c82426250d7f3de27167fc2a1f0e85be2211782be62314 ++
      wordBlock 9 60 0xad576cb66b25aee171ba58ad16eb9d7ed969bad82cf6db9586a151a7d4aaf58aa53a9b55ab54e6f3a9dcc66732a452687389b4e66147a15327d459fcd69746a05067934 ++
      wordBlock 9 60 0x210fc80442091486381d8e878391e8f862341b8cc6a321b0b8602fbedfaed7fbbe030f8dbc5eaf381c46271d92c163ef783c5642f984c5e470d8cc2d7ab35bae58ed56f ++
      wordBlock 9 60 0x41a6d2a643497ce47832998ce6a3b9acc061399e4f4683e9f8da70371d4de633b1f0bc7136188e87b2d974b8542a95cac5a2c9609a4e2813ca6522891892482392c984a ++
      wordBlock 9 60 0x5f30d92ce5db1d64d15e30990cd5128d52a650ab14aa8502c55cad53a9160aa57aad0a8643a293e8845a01309246205049949a51129d4f23d089c4b1fd2e9048a35348e ++
      wordBlock 9 60 0x583c22ea75bb1dcf27339deae5743d1ece976bbde6f078b51aadc6db85aed869b69c0e36b365c8dd71379beb55b2d174d25bb3da0b35c2fd8aca5cb0182c665b317ac4 ++
      wordBlock 9 43 0xac582d140a45424110984a23138843e200d864381d0d0782a130b85828180681c1200060480a0a0801810040700c0202).toArray

theorem row3169_length : List.length beta1betaModes.m1089.bad = 403 := by decide +kernel

theorem row3169_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1089).kinds (stencil GateBits.models[3]! 3169).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1089.bad beta1betaModes.m3169.bad row3169_addresses 0 100 = true := by decide +kernel

theorem row3169_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1089).kinds (stencil GateBits.models[3]! 3169).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1089.bad beta1betaModes.m3169.bad row3169_addresses 100 100 = true := by decide +kernel

theorem row3169_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1089).kinds (stencil GateBits.models[3]! 3169).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1089.bad beta1betaModes.m3169.bad row3169_addresses 200 87 = true := by decide +kernel

theorem row3169_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1089).kinds (stencil GateBits.models[3]! 3169).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1089.bad beta1betaModes.m3169.bad row3169_addresses 287 70 = true := by decide +kernel

theorem row3169_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1089).kinds (stencil GateBits.models[3]! 3169).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1089.bad beta1betaModes.m3169.bad row3169_addresses 357 46 = true := by decide +kernel

theorem row3169 : Transfer.Receipt (stencil GateBits.models[3]! 1089) (stencil GateBits.models[3]! 3169)
    beta1betaModes.m1089.bad beta1betaModes.m3169.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3169_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3169_window0 row3169_window1) row3169_window2) row3169_window3) row3169_window4)
  rw [row3169_length]
  exact h

end Seven.GateSheet.beta1betaTransfers97
