module

public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers32

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row460_addresses : Array Nat := (wordBlock 9 60 0xcae5b57ac99cca69a1d162f1959ac56b2f98c6e3a9149bd5eef97dbf5fef380cee7b7bbeb359ed169b55aecb6cc0e0b53aad8eca994da753ea151a5d2adb6ec9e538fc8 ++
      wordBlock 9 60 0x9acda170cd2e9b73ba87c42592d83c236fb8e1f12130aa954e0b06d1e9383c286c3a3d1f90476439fd0727952492c9a4722d9ed37fc09ecf277b5db627152894caa4f2b ++
      wordBlock 9 60 0xc7e430b86a150e2511cce6a894589c538bc6aad528d47ab55ec15fb8dcb379cc3e22e774b0d8a2f18d3ea2c7649d4e62d15c8e4a391bd7ec2331addef2eb7698cc2ef78 ++
      wordBlock 9 60 0x6cb620704269389e4c28144a4536030566b41c8e876386d36deaf43fa010282422150c8372b996ab65e2f58ec870b8ab75c974be7f3eaed7b5baec1e126f38a0506e16f ++
      wordBlock 9 60 0xb860321a0d8702c7c3db91c6ae569f4fcfe7fb5c3c1f10075e0f180c012e984d26d38994ea7996cc57ac09049793cc64331a0d46c371892c94bf5f2c96302361b4dc6b ++
      wordBlock 9 60 0x54844bacf53aa1188d3d1e406023b9e0ec8b6a381208f2311c0a0448a488a8e633b80c0773ba0a8557b3dc422266b3926946ab58ca66339a0d26a322592aca64ab156ef ++
      wordBlock 9 60 0x168b8ae5844a2972ba763b45029178c0b45953294545674a8d48422080400703890c884037aedfa1209978be7239b0986d068988c6743ab118ad26996cb8603085428aa ++
      wordBlock 9 39 0x2c183c1eb71baf97d0341c26138f87ede6fbedf8080489448a25083c200a11be13ea0158b10e885bae1d4eb).toArray

theorem row460_length : List.length (alpha1betaModes.m1803.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1803).kinds)) = 459 := by decide +kernel

theorem row460_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1803).kinds (stencil GateBits.models[3]! 460).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1803.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1803).kinds)) beta1betaModes.m460.bad row460_addresses 0 100 = true := by decide +kernel

theorem row460_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1803).kinds (stencil GateBits.models[3]! 460).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1803.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1803).kinds)) beta1betaModes.m460.bad row460_addresses 100 100 = true := by decide +kernel

theorem row460_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1803).kinds (stencil GateBits.models[3]! 460).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1803.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1803).kinds)) beta1betaModes.m460.bad row460_addresses 200 87 = true := by decide +kernel

theorem row460_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1803).kinds (stencil GateBits.models[3]! 460).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1803.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1803).kinds)) beta1betaModes.m460.bad row460_addresses 287 70 = true := by decide +kernel

theorem row460_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1803).kinds (stencil GateBits.models[3]! 460).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1803.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1803).kinds)) beta1betaModes.m460.bad row460_addresses 357 59 = true := by decide +kernel

theorem row460_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩ (stencil GateBits.models[10]! 1803).kinds (stencil GateBits.models[3]! 460).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1803.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1803).kinds)) beta1betaModes.m460.bad row460_addresses 416 43 = true := by decide +kernel

theorem row460 : Transfer.Receipt (stencil GateBits.models[10]! 1803) (stencil GateBits.models[3]! 460)
    (alpha1betaModes.m1803.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1803).kinds)) beta1betaModes.m460.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,1,2,5,4],[0,2,3,1,5,4]⟩,row460_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row460_window0 row460_window1) row460_window2) row460_window3) row460_window4) row460_window5)
  rw [row460_length]
  exact h

def row462_addresses : Array Nat := (wordBlock 11 60 0x6c2d7db0307610da5b53bb774de5bd311624f15e2499934ecdd93b175eec23bc7884f0a1d23a39712dd722e376eeda34c6a6eadd9ec3d9730e5e14c2a9c7389dabb461ac39682cf99f341c138171ce35cd399 ++
      wordBlock 11 60 0x676cf1ab3555fec01a2b46772ee1a7b50782f0187b108670d1d73ac756ea9d6c718e4e21c3bd27a714227b3d67cc8990bbd7793c278c738e8e31c5b8a712e59caaf95f508e123a2742bf57f332662d89b1b64 ++
      wordBlock 11 60 0x706f29e5b9071ee49c8aea5d2d45a939c736c9d9432a656cb194b536a8d9db4343688d1da43776f0efddf3c3784fc1f8ba774aea5d43a670ce15e73cf728e4d7baf85e8bd57b2f3837071d039f73ce7596b2e ++
      wordBlock 11 60 0x8113ae752e75d13be7740d81cfa1f4b5d6bcff5ff2b15651d63b4de9bace59d2b7570d05a14e79ccb3165bee7df2ea5cabb5790060147b8f90660d4e19c13566a2d85af3666c40580d3a6744ed9d91b637384 ++
      wordBlock 11 60 0x5610fe20417830cdd9c48f92112224bd67af246494c4986afd604b4966c618bcbc9770e61d4c698b33265bc879335e6b2d95b6b698ab169b936d6aad654eaa22644d9a2dedbe31f640d25a534b698d35a7407 ++
      wordBlock 11 60 0x90327a4ead25a2f31e6af15e52fa5eaa554cc2d864ca992b816fc0b8192da5ab1b634c65642c998330189b1455aaba584d29a6df5bf30560cc05813036090ee1e4c898ec95932cd59d33a66c1182514a28aaf ++
      wordBlock 11 60 0x57d2b256ac458715229c588af18a30c9f94119a32c708debc177c8490722e4648d91ca8d524a69532aa55ca894f2956f49892f02a04b5b6b8dcdba45d8c121a42c7a8f2bf17dc8890f2564b4af95d2724dc82 ++
      wordBlock 11 60 0x8b2d65ad2ab558dc5b946c8d6c798ec21844fa9f5c5c8b6b1d62ac68ad1563fc805b8b762fc5e582b095aab689d2c65937f700b857136d6dcdbdb836b6d919231ca19451a233ad35a8ae55d493929396722bd ++
      wordBlock 11 60 0x78cbad763096150ba16cbf81f0421041f660cbe1842f87d0f61b4358270520ac1684d0959b3358650c559ab48851162344788910e20aca8710de6142c856c9191c4b894bb5773e27c7226454a39490760f45a ++
      wordBlock 11 60 0x4fc0580ba6d4dc8ad161b8372f75ee4da7a2f41efbde7c8f95f33e76b0d5d54aaa7f6fe1fcbfa7eeff1fb31c7e6fca3f47d666cd19fb407aaf51f0be07d8fb5b3365800ffdfabf49bef6ded404806b9972bc7 ++
      wordBlock 11 60 0x4f49dc3a07350aa19420e11c49a5350d019ea354713a540a855129f08810c8f1f23e6198329342281f04e0854d69b086897294a04578b01b8374660eb1d824449139532a689e1bc37a00000a3546c02c0627d ++
      wordBlock 11 60 0x13c31061a4749091914a2a26e1802fa514a49712ea5e4b60ec1e11712a2587998b486284510d51ac4d82d2554ac4e138a7221e261412831be38132a66516a314ea9e22246c4da674d028c5228f5204c13c279 ++
      wordBlock 11 60 0x434a454908710c0e41d10b21887d1010921424047a534a84f89f8700de48c4a0932588bd1811a1322687a24448a88d1224f4a09652d11c1783d46491d24e3e112a261fa3f92fa6026689d1423c47a8f91d89d ++
      wordBlock 11 60 0xf41ec3c8783fa7f92124114027d03a0840a8180a01511822c530a54168301102304808508a1249a9390ba1842a8584208309e140f81f14fea004007f10420504a0a0380740f01f04023846a0d41c09c14219 ++
      wordBlock 11 60 0x3f47fd0020f42092d262134287a8f5a734e8634c622144440c822574b08750f12f25c0fc202754ec6d8db8bb4028080480a1ca3981582c436870f61ed22444cc8990406810238480d019ca09403dc7bd3da7c ++
      wordBlock 11 60 0x24c38ce69ce1ec3dcd81b13a474cef1df08c114e39c8392718e81d139e3e47d1b2366228449d43aa784f11e33c04f4271281c81643586c24236ce61f61e23c8440fb1f8768ed9350c61909da6f4e01b4371f9 ++
      wordBlock 11 60 0x32464d4528903406c740e732c65cce19d33c67c2f05d05c0bc1802d3486954aa960b015c568ae23e48130a6220e4203106152ea60871221bc6a8d58ed1dc790f292b2205ccba0b41663606b92d3586b4e11c3 ++
      wordBlock 11 60 0x332758eb85c0b60a4150560aa1042117b2f8700e098e31e668cd9a2346a4d4a0772fa5f85f8c03887151fa4002404c8090206e0e0d31a70961282604d1b4364bf98030260829051182308c498a39472cfa9f4 ++
      wordBlock 11 60 0x4a098b39680d21a88a9163506a4829061a834cec1d929852cc19843746ed31a64340684548aa536a70951292a053cbb97830a6189212507c0f4bc97a1722e8c398837c6fc2a05300801403007010650ca998 ++
      wordBlock 11 60 0x19031ca31474668d0fe1fb35c6bc748ea3b8774b696e2644c43a8762905251ba3817c2f4ad95c18c3140700f020044069652cc925250d21a25acb603506c32c650490fa1f91ca3a2ba57943a88030064538a8 ++
      wordBlock 11 60 0x3f07dd16a2e29a538588b22aa558af9602de5c0f31e70e21c8560ab288514bb1754628c8a895236a6d05c0b716a2d8780ef2b2568ab95800400cb19642c2588670cd2003fcb496a0640cc1a0312e25c8f41e9 ++
      wordBlock 11 6 0xa1143230464a9954).toArray

theorem row462_length : List.length (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) = 1266 := by decide +kernel

theorem row462_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 0 100 = true := by decide +kernel

theorem row462_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 100 100 = true := by decide +kernel

theorem row462_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 200 87 = true := by decide +kernel

theorem row462_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 287 70 = true := by decide +kernel

theorem row462_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 357 59 = true := by decide +kernel

theorem row462_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 416 53 = true := by decide +kernel

theorem row462_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 469 48 = true := by decide +kernel

theorem row462_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 517 44 = true := by decide +kernel

theorem row462_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 561 41 = true := by decide +kernel

theorem row462_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 602 39 = true := by decide +kernel

theorem row462_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 641 36 = true := by decide +kernel

theorem row462_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 677 35 = true := by decide +kernel

theorem row462_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 712 33 = true := by decide +kernel

theorem row462_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 745 32 = true := by decide +kernel

theorem row462_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 777 30 = true := by decide +kernel

theorem row462_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 807 29 = true := by decide +kernel

theorem row462_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 836 28 = true := by decide +kernel

theorem row462_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 864 28 = true := by decide +kernel

theorem row462_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 892 27 = true := by decide +kernel

theorem row462_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 919 26 = true := by decide +kernel

theorem row462_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 945 25 = true := by decide +kernel

theorem row462_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 970 25 = true := by decide +kernel

theorem row462_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 995 24 = true := by decide +kernel

theorem row462_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 1019 23 = true := by decide +kernel

theorem row462_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 1042 23 = true := by decide +kernel

theorem row462_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 1065 22 = true := by decide +kernel

theorem row462_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 1087 22 = true := by decide +kernel

theorem row462_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 1109 22 = true := by decide +kernel

theorem row462_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 1131 21 = true := by decide +kernel

theorem row462_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 1152 21 = true := by decide +kernel

theorem row462_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 1173 20 = true := by decide +kernel

theorem row462_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 1193 20 = true := by decide +kernel

theorem row462_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 1213 20 = true := by decide +kernel

theorem row462_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 1233 19 = true := by decide +kernel

theorem row462_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1827).kinds (stencil GateBits.models[3]! 462).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad row462_addresses 1252 14 = true := by decide +kernel

theorem row462 : Transfer.Receipt (stencil GateBits.models[10]! 1827) (stencil GateBits.models[3]! 462)
    (alpha1betaModes.m1827.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1827).kinds)) beta1betaModes.m462.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩,row462_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row462_window0 row462_window1) row462_window2) row462_window3) row462_window4) row462_window5) row462_window6) row462_window7) row462_window8) row462_window9) row462_window10) row462_window11) row462_window12) row462_window13) row462_window14) row462_window15) row462_window16) row462_window17) row462_window18) row462_window19) row462_window20) row462_window21) row462_window22) row462_window23) row462_window24) row462_window25) row462_window26) row462_window27) row462_window28) row462_window29) row462_window30) row462_window31) row462_window32) row462_window33) row462_window34)
  rw [row462_length]
  exact h

theorem row500 : Transfer.Receipt (stencil GateBits.models[10]! 601) (stencil GateBits.models[3]! 500)
    (alpha1betaModes.m601.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 601).kinds)) beta1betaModes.m500.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,3,1,5],[0,4,2,3,1,5]⟩,(wordBlock 5 27 0x1d0a484777ca00232822d7589d9d96c4cb).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row502 : Transfer.Receipt (stencil GateBits.models[10]! 625) (stencil GateBits.models[3]! 502)
    (alpha1betaModes.m625.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 625).kinds)) beta1betaModes.m502.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,3,1,5],[0,4,2,3,1,5]⟩,(wordBlock 4 12 0x1452689b37a).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers32
