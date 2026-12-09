module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers121

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3438_addresses : Array Nat := (wordBlock 11 60 0x666cf99fb406a4d75b4b82706ceda0b42686d79b536b6d8de1ad3746fedb5b736f70cd11a2b466f6d1da43496c2d89b83876a6d51aab636acd91b8b726e6df1beb4a6aed61acb7e710e25afb606f2de9c2385 ++
      wordBlock 11 60 0x734e6dd238a76cee5dd3a574ce9dccbb7770ecdda39672ee61d53b1764ca194b2a656cd19ab3c696d31a6b656eadd9c033965ccbd9833666ece19eb4e6b6d71b33676d0ddd9d34f6a0d45c0b27658cb598b32 ++
      wordBlock 11 60 0x78cf25e43e27d0f99f3bd87bcf4dea3d5798f7df1be47b2f69edbd27dcfbde7bd07a2f75f03e17dafb1d139f746e79d0ba0756ea1d63ad73ae35c638f71ce41c5b93724e45d7bb075ced5ddba9738ef1cab94 ++
      wordBlock 11 60 0x8290560c41f7e30d61a4208130221f42d85d041fec3f85f1021840f7f501e0343988b0a5fdc3a88f11a153fc8790ee0dc2b87b072163d67caef9e13bd782f01dfbe97b8f35e73eb7d4f5de3bca796f11e1bc5 ++
      wordBlock 11 60 0x8bf1762f4688c11ea3cc748eb1da3bc0e824fc9fbbf47e6fd5fb4028030da21c4282f06610c058070121bc1a84508dfc3f98711121442484d09e12c3183b02e003fe7ff02a1941383d03206c117e10ce20c16 ++
      wordBlock 11 60 0x9292c260cc09a1216434b196530a59cc392b2d2624cb9992d662cd18e51ce2546d89912e27c5089d136374638c314a28c548a71562b4578b116637c708e319234c6a8b516e314488931723c4678cb19a35c6c ++
      wordBlock 11 60 0x96f2624cc8791334a4f49f9412925c4cd9351f23dc889152364648b91d23e50ca597331e644ce921246534a89532aa53cba99326e3ec7e8ff25e514ab97724a564bd9792764b4b698d27241c849272be5fcca ++
      wordBlock 11 60 0x9e93e27ccfa9ff436885169b736a80519a2f4628d51ba4f37280d02a3937672cef9e140e8ed289e33ca8251ea3f37a82d20a534aa6fce6a0d48670507a1143a91509a4742a87d24901206414ad95d2fa67ca3 ++
      wordBlock 11 60 0x11c23c4408c1362684889212024c4a09512e2604c89611422c40882106218428849f74466b4d89a73526acd79c339e744f39ed3f285d12a4b49a714eb9d33aa7acf79fb44e764ed9dd3fa86514a2b36671ce4 ++
      wordBlock 11 60 0x19631c668cc1a8354698d61ae320648ce1a433c680d11642cc5a0b616e2d4618c21622f05f8c41823005c0b917a2f85d8ba138280510a113a2bc5809f13c290530a7150294558ac1522a8568ae14623444887 ++
      wordBlock 11 60 0x21c434819092104108390620a4e49d1422864f89f8ef1e03c47a0f51ec3fc800ee2023dc790f31f03e47e0fd1fc3e87d8db1b8374740e61ce38c720da1da3946f0df1c2388748ea1c03ac760c518c3286c0d9 ++
      wordBlock 11 60 0x2ba5fcc51952d0554c019632e4288e13527a4f08f1212444748f92024848c8991b26c4e09b92924c4a8929272584a0959142304548d11922e45881112276500a092e2624c89692f2604d09990f2164448810c ++
      wordBlock 11 60 0x2cc5a4b51532f25e0c916b2d85f0be97e2f45ecc999434a690b898b290514a214728c52ca614e2b05c8b998c302664cc1a734c5b4b71823345bcb8156306614c219b2bc618ce19d3506a4ab987310678a5154 ++
      wordBlock 11 60 0x3be79cf41b3408814f0a063c47a4f51b93826c0fea0f39c764d89fe3fe800ed1b240276cee14929a540a79592b457cb0174312634c71a034267cb11512a45d4bb19031e688ad95c2c25dcc89a32c6590b2967 ++
      wordBlock 11 60 0x3d67b4faa0e39a74cea1f93f47d8fb9f8410824ea9d635e6b8f71fb3f8760eb9ef39e6d0da9c23e081ce49c8394730e59d03c6790db1bc37e6ecde9be38a718d51f13e4744dd20241482cee9de406831069e0 ++
      wordBlock 11 60 0x4328690aa1642e8611f2414809252522c43886d0f21d43e8851022244684108a2d45c8bd1aa3844c89513a244728f51e24648e8dd2422842890d2222948a6acf99f43a4794f31b7370700e19c438e6b0d69ec ++
      wordBlock 11 60 0x49a9412624e49e9513ca7851ca194caaa5529a143a9b534a8950a674a29615626f4fca493fa94526a7d502a854e96541281500a552d284506a592da85530a5d092134688c118a334648d91d23b4848fd1522b ++
      wordBlock 11 60 0x5c2b8174ac54aa9595827b4f4a4147a574fa9f148aa654a9c14425f4c498d25a534a49752e2ab55cabd56a694e2a2944a654c89793526b4d89b537272516a71522a34ee9cd3aa764e8a354629d53c98530266 ++
      wordBlock 11 60 0x630c658f31a636b895bab8576ae55d2bf57caf15eac8592b35672cf5acb7165aca5a0b5168ad25a6b5d6eade5c6ad958ab2566ad55a2c758cb9172ad55b2b6d6d2c1586b01612df5d6ba96c2c4598b9973ae8 ++
      wordBlock 11 60 0x400240600a016059892fb5f8c2186309614c2d8e322642c0180b02608c0d82b0660ec3588b13628c7d902f05d8bd176aee5debc5792f35fabf987b1061cc7591b155ecbdd7aaf8648be57fb1662ec95932fa ++
      wordBlock 11 60 0x8a1101d03b0780e42184206e0e01e83e07e1181702d044084190330460b0158310600901282604e0a01482a05e0380c00f020010028060320680000100400c0681700e0440401e0380740d81f0240500a813 ++
      wordBlock 11 60 0xf21d03b8760fc1fc3d87c1001f4338690da1b03706a0d01ac388700e61c8378540aa194330560c418c2e8610bc17c300640ae1602c85a0b6170238480921382804f0941482884d0a612c2603506810020836 ++
      wordBlock 11 3 0x1d43c07a).toArray

theorem row3438_length : List.length beta1betaModes.m1792.bad = 1323 := by decide +kernel

theorem row3438_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 0 100 = true := by decide +kernel

theorem row3438_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 100 100 = true := by decide +kernel

theorem row3438_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 200 87 = true := by decide +kernel

theorem row3438_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 287 70 = true := by decide +kernel

theorem row3438_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 357 59 = true := by decide +kernel

theorem row3438_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 416 53 = true := by decide +kernel

theorem row3438_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 469 48 = true := by decide +kernel

theorem row3438_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 517 44 = true := by decide +kernel

theorem row3438_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 561 41 = true := by decide +kernel

theorem row3438_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 602 39 = true := by decide +kernel

theorem row3438_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 641 36 = true := by decide +kernel

theorem row3438_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 677 35 = true := by decide +kernel

theorem row3438_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 712 33 = true := by decide +kernel

theorem row3438_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 745 32 = true := by decide +kernel

theorem row3438_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 777 30 = true := by decide +kernel

theorem row3438_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 807 29 = true := by decide +kernel

theorem row3438_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 836 28 = true := by decide +kernel

theorem row3438_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 864 28 = true := by decide +kernel

theorem row3438_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 892 27 = true := by decide +kernel

theorem row3438_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 919 26 = true := by decide +kernel

theorem row3438_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 945 25 = true := by decide +kernel

theorem row3438_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 970 25 = true := by decide +kernel

theorem row3438_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 995 24 = true := by decide +kernel

theorem row3438_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 1019 23 = true := by decide +kernel

theorem row3438_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 1042 23 = true := by decide +kernel

theorem row3438_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 1065 22 = true := by decide +kernel

theorem row3438_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 1087 22 = true := by decide +kernel

theorem row3438_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 1109 22 = true := by decide +kernel

theorem row3438_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 1131 21 = true := by decide +kernel

theorem row3438_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 1152 21 = true := by decide +kernel

theorem row3438_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 1173 20 = true := by decide +kernel

theorem row3438_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 1193 20 = true := by decide +kernel

theorem row3438_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 1213 20 = true := by decide +kernel

theorem row3438_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 1233 19 = true := by decide +kernel

theorem row3438_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 1252 19 = true := by decide +kernel

theorem row3438_window35 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 1271 19 = true := by decide +kernel

theorem row3438_window36 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 1290 19 = true := by decide +kernel

theorem row3438_window37 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1792).kinds (stencil GateBits.models[3]! 3438).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad row3438_addresses 1309 14 = true := by decide +kernel

theorem row3438 : Transfer.Receipt (stencil GateBits.models[3]! 1792) (stencil GateBits.models[3]! 3438)
    beta1betaModes.m1792.bad beta1betaModes.m3438.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3438_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3438_window0 row3438_window1) row3438_window2) row3438_window3) row3438_window4) row3438_window5) row3438_window6) row3438_window7) row3438_window8) row3438_window9) row3438_window10) row3438_window11) row3438_window12) row3438_window13) row3438_window14) row3438_window15) row3438_window16) row3438_window17) row3438_window18) row3438_window19) row3438_window20) row3438_window21) row3438_window22) row3438_window23) row3438_window24) row3438_window25) row3438_window26) row3438_window27) row3438_window28) row3438_window29) row3438_window30) row3438_window31) row3438_window32) row3438_window33) row3438_window34) row3438_window35) row3438_window36) row3438_window37)
  rw [row3438_length]
  exact h

theorem row3456 : Transfer.Receipt (stencil GateBits.models[3]! 1784) (stencil GateBits.models[3]! 3456)
    beta1betaModes.m1784.bad beta1betaModes.m3456.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,(wordBlock 7 60 0xa101e8d3ab5e6cf932ddc37eddec18b1dcb166d57ab5a751a14a9d49f222c697263ca9b31cbd7d059ba76fe1346af204388d9bb8 ++
      wordBlock 7 48 0x80ac56b97b062c96a754a51a44ca12a0447d09d3878c17346cc952c4ca10244478b0c30708122838d).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers121
