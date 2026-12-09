module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers166

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row4950_addresses : Array Nat := (wordBlock 11 60 0x64ecbd9bb40690c8194330670cd59eb41692c8594b3163ace5a134a644ca99933a68ad358db43696c8d95b33676c9596b44698c918e32c668cf19f34663cc99973366dcdbdb636d6e0dc5b93736e8dd5bb377 ++
      wordBlock 11 60 0x6f8df5bcb81706dfdc038d712e4dc538c728de9bc3826fce2dcab8471ce15c7b9e73ee71ceb5369ed51a83556a2d49a735b6aed71ac35d6b2d69ab35e6bed95b0b666c4d9db1b646c0da1b4b6a6d6cfda3b1f ++
      wordBlock 11 60 0x79cf59ef3ed7dcfadf63c3784ef9e03bf782ec9dd3b3776eb1da3bc748e85d5ba776aef5d73b675eeddd13a374ae81d53a6750ea5d83b875aec5dcbc478af19e3b9b734e59cc397732e19c8387722e21c937b ++
      wordBlock 11 60 0x808ff202bfd80cff9f9bf47e0fc9fb3f77f3031fd407816fbdf8bf57f0ffe0440082904e0b4157d2f9df53e87ccf2de4bca790f31ebbdf7b0f81ecbe17c8f95e9bdb7a4f3de6be37a2f51ee3da7c4f41eabdd ++
      wordBlock 11 60 0x8b51762f4538b7186314638c905e0cc1883506e0e42083d07e0ec398630ce15c328550921a42c8470d616c3685d09a13c218450961442986f0be1c4308770ea1ec3c82303e0941081b03a04c0181500a01bfb ++
      wordBlock 11 60 0x24450ca114528851ca31412804047f902200414819062084248390a2103f07f0f81fa3e47d0fb1ec3de1f44087f1062144388b1122344789b156274568911262e45f8c113e2bc508b11322a44a8a316625c52 ++
      wordBlock 11 60 0x302608c21832fa5f8c017f2604c89893326a4d09e13827a4e49d1362764dc9f13f230440959232324449612423a4548d11225a4948d91325c498941202184708a12f24e42c8691623c47c8712924245c8792a ++
      wordBlock 11 60 0x322628c919a336670ce9742e65bcb89702e45f0bc1792ea5e8bb17b2ee520a49692c0538ab16a2c253cab94a2a456cb59622a0560b61632a2564ae15a2cc5b8ae96529654cb69642ce578a61542d057ca6955 ++
      wordBlock 11 60 0x38c6b4da9bf38e720e51b734e6bcdb1b93826a0d81ba384698d71a93626ece19b8380724d51b2378710d59b337a714e99d43aa758ec9da3ae760cb99932c660c5993318650c699530e63cc318e310640c2989 ++
      wordBlock 11 60 0x4027f1021f83fa814ff2063fe81d0020841282905a0c3da7bcf61ee3c47a8ee1e43ba794ef1e63be79ced9e33d6780f41e13d27c0f89f23e672ce79cc3a0734e89ce3a467ccf1a1346680d11a53486b0da1be ++
      wordBlock 11 60 0x4a294929a544aa9712c25b4ae9752ca5a4ac9792fa634c29893024e49e8510b21342a8610d2174328710f21b43a8490820e41a83d08a1f44488110a2644889511a274528a9141f43ec7d4fb9fa4047ed019f9 ++
      wordBlock 11 60 0x4ec9e148a92526a514c29652ea554ca9a536a714528e510a3144a8d50ea2d47a9048a91923a4849293126a4a4968c11922b4588b51722f4629011aa4146c9091ba434709111ca3d47c8cd1da3f4688f11d250 ++
      wordBlock 11 60 0x5c2b8d732e554aa9153aa6552aa155aaa53aa7d4f2a1546a81512b3564ab5562b1560abd57281504a1141a8550c9a935a644ca99d34a664d09b53726c4fa9c93f2734fe9d1402754f49bd3ba794f69c13e271 ++
      wordBlock 11 60 0x5fabfd7f300602c0d812d65aaad95a2b8572aed5d2b756aaf15eabe57eb0160ac2590b4564ad2586b29662d3588b3562ace58cb3d63ad0596b51752e95ceba175aec5aeb616e2e05b2b756dadf5b4b79712e4 ++
      wordBlock 11 60 0x40140200700c0240400b01404c0901502805c0b0110200340600f01cc1182b07610c1984b0a616c358630e61ec4188b12626c518ab16632c698bb185f6be977aed5e0bb978af25eabd97a2f35eebe17cafc ++
      wordBlock 11 60 0x9613c288690d01b43606a0d61c0370710de1742e0610ca17c318600c8178310660ce0bc1882e0600c8198280520b41582c0540d81b83406a0600c81a03607c0e81e03808c108220400981382404a00400003 ++
      wordBlock 11 60 0x1582a4568b01622c85a0b316a2d85b87c0fa1d83b8730ea1c83a0790f61e03d07e0fe2004085b0b40e01c83a0760f41f8410800f01f04508811c2304208615c2605809a16427053090150248500a415425056 ++
      wordBlock 11 60 0x1de3a0760ea1dc3a4768f01e43c4798f41ea20841888112218438851082284588d11e240488921262304709c1462584e89713c2604f8991402544d0a114a26c510941482e85d8b8172298538ab15e2a8570a8 ++
      wordBlock 11 45 0xbc17a300608c21882f85f8c318a328658c618e320648cc19a3386b8cf1b03406a8d91bc3446d0d21b634c6e0d41ba3586f8e01c2388718e61ce390728eb).toArray

theorem row4950_length : List.length beta1betaModes.m3816.bad = 1125 := by decide +kernel

theorem row4950_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 0 100 = true := by decide +kernel

theorem row4950_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 100 100 = true := by decide +kernel

theorem row4950_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 200 87 = true := by decide +kernel

theorem row4950_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 287 70 = true := by decide +kernel

theorem row4950_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 357 59 = true := by decide +kernel

theorem row4950_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 416 53 = true := by decide +kernel

theorem row4950_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 469 48 = true := by decide +kernel

theorem row4950_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 517 44 = true := by decide +kernel

theorem row4950_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 561 41 = true := by decide +kernel

theorem row4950_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 602 39 = true := by decide +kernel

theorem row4950_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 641 36 = true := by decide +kernel

theorem row4950_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 677 35 = true := by decide +kernel

theorem row4950_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 712 33 = true := by decide +kernel

theorem row4950_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 745 32 = true := by decide +kernel

theorem row4950_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 777 30 = true := by decide +kernel

theorem row4950_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 807 29 = true := by decide +kernel

theorem row4950_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 836 28 = true := by decide +kernel

theorem row4950_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 864 28 = true := by decide +kernel

theorem row4950_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 892 27 = true := by decide +kernel

theorem row4950_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 919 26 = true := by decide +kernel

theorem row4950_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 945 25 = true := by decide +kernel

theorem row4950_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 970 25 = true := by decide +kernel

theorem row4950_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 995 24 = true := by decide +kernel

theorem row4950_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 1019 23 = true := by decide +kernel

theorem row4950_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 1042 23 = true := by decide +kernel

theorem row4950_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 1065 22 = true := by decide +kernel

theorem row4950_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 1087 22 = true := by decide +kernel

theorem row4950_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3816).kinds (stencil GateBits.models[3]! 4950).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad row4950_addresses 1109 16 = true := by decide +kernel

theorem row4950 : Transfer.Receipt (stencil GateBits.models[3]! 3816) (stencil GateBits.models[3]! 4950)
    beta1betaModes.m3816.bad beta1betaModes.m4950.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row4950_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row4950_window0 row4950_window1) row4950_window2) row4950_window3) row4950_window4) row4950_window5) row4950_window6) row4950_window7) row4950_window8) row4950_window9) row4950_window10) row4950_window11) row4950_window12) row4950_window13) row4950_window14) row4950_window15) row4950_window16) row4950_window17) row4950_window18) row4950_window19) row4950_window20) row4950_window21) row4950_window22) row4950_window23) row4950_window24) row4950_window25) row4950_window26) row4950_window27)
  rw [row4950_length]
  exact h

end Seven.GateSheet.beta1betaTransfers166
