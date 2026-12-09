module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers38

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row596_addresses : Array Nat := (wordBlock 11 60 0x614c2d84309796f31c4389618c36013fe7ff006002504a2798f3b516a500e0229a5368690d9ee3def5dec40d81ca8551239474aa154a304627f0feb636c8fa5f52ac55a9b5372b3568a2d462b75709893f234 ++
      wordBlock 11 60 0x82b05a0bc1883506e0e4196d6db12d25b65ecc12f25f4068092524b83f08210c22849096134234ba97158ab24ea9d93ba7866ece13da794f48250442e8570aa1642d68ad192724f41c83d5caba46e8e140a82 ++
      wordBlock 11 60 0x708e15c138358cb1dc3387794f19e3bc9790e3dc8391724e4dca1ed3d8e55cb40c8130220540b6c2d89ceb9e4588b4fa1f582904208c13824a9953b1c63ac798fba3748c698db206427ecfd3e8644c8dd2ba6 ++
      wordBlock 11 60 0x744f99f23e37caf9e0ec1e5d6bb12c259400805f83ec7dafbdf72af560ed5db28951481903ab556cbf57f3bb778ef5df3b97748350637c77ef017fb00782f09f8bf27e6fd1fb3f77f0fd532a664fea01a7b50 ++
      wordBlock 11 60 0x76eee162b0660e795a7380702f15fea1442b01a039eb3d4e35c728550cf3de83d17a4f51eabd67a68610ca1742ca7d502cf5a0b45692d35a87ccf92d55acf7deebdc7bcf8120a4248a90d2224648e7e4fc3a1 ++
      wordBlock 11 60 0x584fedfe30460ab0d6234d692d29a634b624c4d4f31462ae2dc62ce438875cdb9c4548ad1da3c47a8f9cfba047e901242496d48790fba7750fadd9bb4676cf1302614f89f59fb4067acf9bd37b682d09a1b44 ++
      wordBlock 11 60 0x654cad9632d65cda5b33656ceda0ff9fe5e2bc979af4666cd177af05eabd97baf866acd9b6b6e6dedc1b93736e8dc502a04852a4d4a2fb5f8a5d4aa966f2dd9bab776f0a614ca0b4148d51b2634c8afd602c1 ++
      wordBlock 11 60 0x674dfd5eabe604c0da41e4788fe9e6bce620c44f41e96b0d51aab576ac84909a9c53af69eda2444ab3166a694d4d65ad35b6b8d79afb606ba8a1149f13e089d132a454ab8d7226b4d87d8fbaaa556c9d94329 ++
      wordBlock 11 60 0x522a4980abb578d1dbeb7e78678dfcb8a4a494d8730f42084533a684a89558b3177b303d1722f50ea216cada5b6b71f0be25bab796fae05c2b898c3195ceba1572e95d4c959326f4e09c5393316649cd3a339 ++
      wordBlock 11 60 0x1682d46b0d72764f00c81806a0d03286444488d642c96a6a0d4240572ee6151aca596e65cd2d75b0c91192335cab992b257752ea910221498935d6bae756eb213c285dabb9d7bb0762ec946a8e5f2be947a90 ++
      wordBlock 11 60 0x2384748f11b314624911210881141402924047cc618b1da3b8a915310e2184408911422c4688c2a8554240490540acec9d80ee1d86a0d51de3c04f89e142280788f20f41ec9993214428c520a50600c42684c ++
      wordBlock 11 60 0x20a410d69ae35e6b0d89b00cc19c1b03736a6d0839063666c8ba1752ec5ccdd1b92f05dc3506b2f85ec100212f45e4de1bb182308a81510a61482a8541863102b0570d81b41f03f3026002c05904a0908d119 ++
      wordBlock 11 60 0x206408af15d2be25c4b01302451ca31702de5b8b68e11c45c8b89b736c6e01d83a3806fce083d078734e619132075ceb08f11c0bc171df3bc780490930660c8f11e12c858cb11612c0598b29682ce6a8d49ab ++
      wordBlock 11 60 0x2720340600f01c4f89f93d0220408610b2d85ac4288402a050600bf22844c8911129c53c8b1152fe5f8be85b0b410c2118830e6183987231c634c78750e81883184b09464cc919f33c3fc7f0fd1f63f080900 ++
      wordBlock 11 60 0x3443e87c8f834c694d41a70d21a04a8941c037c548a8288514a114322043ca614d29452c1c838190324718e4136268758ec13a2701682c0f21e09592a2524a0588b025a4b09792e2624c0ac95a2b04e09b93a ++
      wordBlock 11 60 0x336668ce99c00e0186d0d81b20240400b0140740e10a2124200f81e21c434df1bd1302643786e23045c2f85e02e058750e93a2740e99d21a034492924246754ea12724c29c5307f0fc4d89a93434868cd09a0 ++
      wordBlock 11 60 0x2b6570008001702d85b803004014020db1b83746f16a2d206c0d0bd17c14428183304614c204708c1742e0cf19c2bc570e51cc39c740d21a6184301562ae654ca04f09c1f43e19933065ccb0b31643dc7a8f6 ++
      wordBlock 11 51 0x2044014028208c11083104524a40ab1542ec5e0b917409c1304108070ce11c53882b4561c738c31c628c6392720e59ca198334650cb39e738388703b6768ee9dc122240798f4).toArray

theorem row596_length : List.length (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) = 1071 := by decide +kernel

theorem row596_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 0 100 = true := by decide +kernel

theorem row596_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 100 100 = true := by decide +kernel

theorem row596_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 200 87 = true := by decide +kernel

theorem row596_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 287 70 = true := by decide +kernel

theorem row596_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 357 59 = true := by decide +kernel

theorem row596_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 416 53 = true := by decide +kernel

theorem row596_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 469 48 = true := by decide +kernel

theorem row596_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 517 44 = true := by decide +kernel

theorem row596_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 561 41 = true := by decide +kernel

theorem row596_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 602 39 = true := by decide +kernel

theorem row596_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 641 36 = true := by decide +kernel

theorem row596_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 677 35 = true := by decide +kernel

theorem row596_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 712 33 = true := by decide +kernel

theorem row596_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 745 32 = true := by decide +kernel

theorem row596_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 777 30 = true := by decide +kernel

theorem row596_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 807 29 = true := by decide +kernel

theorem row596_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 836 28 = true := by decide +kernel

theorem row596_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 864 28 = true := by decide +kernel

theorem row596_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 892 27 = true := by decide +kernel

theorem row596_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 919 26 = true := by decide +kernel

theorem row596_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 945 25 = true := by decide +kernel

theorem row596_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 970 25 = true := by decide +kernel

theorem row596_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 995 24 = true := by decide +kernel

theorem row596_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 1019 23 = true := by decide +kernel

theorem row596_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 1042 23 = true := by decide +kernel

theorem row596_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1311).kinds (stencil GateBits.models[3]! 596).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad row596_addresses 1065 6 = true := by decide +kernel

theorem row596 : Transfer.Receipt (stencil GateBits.models[10]! 1311) (stencil GateBits.models[3]! 596)
    (alpha1betaModes.m1311.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1311).kinds)) beta1betaModes.m596.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩,row596_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row596_window0 row596_window1) row596_window2) row596_window3) row596_window4) row596_window5) row596_window6) row596_window7) row596_window8) row596_window9) row596_window10) row596_window11) row596_window12) row596_window13) row596_window14) row596_window15) row596_window16) row596_window17) row596_window18) row596_window19) row596_window20) row596_window21) row596_window22) row596_window23) row596_window24) row596_window25)
  rw [row596_length]
  exact h

end Seven.GateSheet.beta1betaTransfers38
