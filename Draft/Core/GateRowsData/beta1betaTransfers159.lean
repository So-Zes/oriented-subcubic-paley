module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers159

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row4708_addresses : Array Nat := (wordBlock 11 60 0x6c2dbdb636b6dcdb5a2342686df9be37b6fadfdc338370ae11c3b8d716e31c9b9071ee49c8b9972ee61ceb9b738de9bc3796aedd5ca39e6d0dd9c039a6d2e05c13586d4e21c737772ae59acb89714d59b3b74 ++
      wordBlock 11 60 0x772edddd3bc752ec5cfba474ae9dd33a8754ebdd83b476ae85debbe75ceb1d93b3776eb5d13526c6d4db83546e2d91b93556cad99b9b4868ad1da334c694d25a5b4f6a0d35a73516b8d69adb5d6bcd89b035f ++
      wordBlock 11 60 0x7d702a04c0882104607c167fb01a0f4028070060dbe47d4fa60e41483b001f2bd0790f55e53cd784f71ef3db7baf05ec3c678ef15e4bc077ef51e9bda7b2f3de1bcc788f45e93ce796f59ebba3756e81dc3b6 ++
      wordBlock 11 60 0x8590b60fc208430da1bc308630fa1ec2e86909e11c32867092143f67eaf8605c0d81903a09c1282eff9f1bec830fb5f9419834ffe02c0480efb9f13f87f8fddfdbfa7f2fc1f7c157e2fd1f9be07bef9df33e8 ++
      wordBlock 11 60 0x8c317e314608cf1c229c478bb17a344698e31de2a4558ad10220c4488710a2544b8a11f23ec7b8c719232c6a8e51e237c768e91d63647e8db1ce22c4689d1ba27c2984509a1c43a8730ee1e42586b0aa17c2b ++
      wordBlock 11 60 0x9092565a4b590522a52cb19652da5bcbd90120645c8d91923a49c9492d286514a394d2b6574af9712fa5cc8591f2425d4a79512a65dcaa9612f24344d8a31ae2944c8b51662bc5b8b11723343f8911263cc7a ++
      wordBlock 11 60 0x25c4e8901242464609b9212444ec9e1192104e09c91620e45c7b0ed1f23e8800f01dc3ec7e0fd1ee3e0798ef1fc3fc808f41ea3c47948390f25e4c49b9332724d47f92324a4ec9f93d282524ab9592ce44489 ++
      wordBlock 11 60 0x2ea56caf95e2c2580a614d2d6570ae9432d85b4b9974284528a590d224418939262264508791f2504d09b1322664d49891521842c8711022246c8d11d23c470829022064108510924a4ac9492a25a4b097930 ++
      wordBlock 11 60 0x31e640c899d306688d099632e68cc71a433e608da9953406c8d898d2b0568b49652ce5a8b31682de550a09472e25c0a4149288544a81532a455cab1552b24f89f94027a518a294f29c590b19622dc5c8bb177 ++
      wordBlock 11 60 0x3b6770ee9e03c2778ef9c9376718e39ee3aa758de1f03de720c61ac3566a8c317e2fe604d79ae36864cca19e36062cbc1a633461cbc980366660cc99c336694c2185314620c497c2f45ecbe9a934e6a0d6992 ++
      wordBlock 11 60 0x4408851121041e86d0b22d45c8090ba183f686501a0e434894fe1c53a2734f41ea3d87a4f59ed3b46d8de9c03ae760e09c23a0748e99b93746dcdc1be37e710e19cb394730e79ce3c478cf21e63ca79cea1d9 ++
      wordBlock 11 60 0x4c498d222654c8915262664d6935272674b8975202684827d0fa9f84028ad1620c41a855121f94087c50021142488d132274507e90f21c43a8a4f921343e815032073e67d8fb9fd3fc7fd1520841482d04a14 ++
      wordBlock 11 60 0x534a6d4e27f4f29f93c27b5029e9402774fa9d93e23e47e94128a4f45e9492f2314768f12124648e9612ca5f4d28c11ba434ac95d302614d49b12d2324668d11aa364708e51d23d4909252524b4a69512aa5b ++
      wordBlock 11 60 0x576ae95e2a2542a914eab254ca95542ac552aa953aab55aad95aab7568ac1572b155eae55c274504a0d422854e6a1943a885129b53728a516a3146a934eaa3d482915249bd3829452aa594ba984e29c947299 ++
      wordBlock 11 60 0x5dcb7d6f2dd5c2b8172ae35c8b8975aed5d4bb173ae95ccba178af25debc179abf580af96dadc5b4b21622c1586b095eac658ab1d682ce5a2b4967acd5a6b556bad45acb31652cb592b656c2a353ea79502b3 ++
      wordBlock 11 60 0x65ecc198b3266ac658ab14630c5d8b31f642c8191326648c9591b27652ca19531a636c718eb1e5ecbd57baff60ac11832f85f2bed7a2fd5f8bf97d30a60ec2d84309618c0d80302602c3587b1161cc4189b12 ++
      wordBlock 11 60 0x460b01702a0560b4148270500c4178320600dc1c0140120080700100000c0200500c01c0400a0160300680f0200440901302a0580b81803206995b2e658cb599b3466cce19bb39674cf19db3d680cf9a0b3f ++
      wordBlock 11 60 0xfc11c220430bc174200610c417c3004608a1042105c0921282584809e1382684c0a01442b8530aa158290540b01682c85b0c818c1103406a0d81982003e06c0e0390740ec1e03d0420780e83e07e09812824 ++
      wordBlock 11 60 0x116254490931282584688c13025c4e09b1342644f09d13e284518a0144290550a911c240478910ce1a0330821062043786a0d22144206b0ca1b43606e0f81d03b07d0ea1dc3d07b0f01e4400730e21c83807f ++
      wordBlock 11 60 0x1be380708e21c6390730e81ca39c748da1ae3646c0ea1d63b0560ad15c2c85c0b91742bc580bb1782ac588b317a2f8620c118430c5f8c518e300630c816e2d85a0b519232865889150294530a711021c4308a ++
      wordBlock 11 15 0x334670cf1aa36c6e0dd198340698d41ac344690de).toArray

theorem row4708_length : List.length beta1betaModes.m3114.bad = 1215 := by decide +kernel

theorem row4708_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 0 100 = true := by decide +kernel

theorem row4708_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 100 100 = true := by decide +kernel

theorem row4708_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 200 87 = true := by decide +kernel

theorem row4708_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 287 70 = true := by decide +kernel

theorem row4708_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 357 59 = true := by decide +kernel

theorem row4708_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 416 53 = true := by decide +kernel

theorem row4708_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 469 48 = true := by decide +kernel

theorem row4708_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 517 44 = true := by decide +kernel

theorem row4708_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 561 41 = true := by decide +kernel

theorem row4708_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 602 39 = true := by decide +kernel

theorem row4708_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 641 36 = true := by decide +kernel

theorem row4708_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 677 35 = true := by decide +kernel

theorem row4708_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 712 33 = true := by decide +kernel

theorem row4708_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 745 32 = true := by decide +kernel

theorem row4708_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 777 30 = true := by decide +kernel

theorem row4708_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 807 29 = true := by decide +kernel

theorem row4708_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 836 28 = true := by decide +kernel

theorem row4708_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 864 28 = true := by decide +kernel

theorem row4708_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 892 27 = true := by decide +kernel

theorem row4708_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 919 26 = true := by decide +kernel

theorem row4708_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 945 25 = true := by decide +kernel

theorem row4708_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 970 25 = true := by decide +kernel

theorem row4708_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 995 24 = true := by decide +kernel

theorem row4708_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 1019 23 = true := by decide +kernel

theorem row4708_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 1042 23 = true := by decide +kernel

theorem row4708_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 1065 22 = true := by decide +kernel

theorem row4708_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 1087 22 = true := by decide +kernel

theorem row4708_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 1109 22 = true := by decide +kernel

theorem row4708_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 1131 21 = true := by decide +kernel

theorem row4708_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 1152 21 = true := by decide +kernel

theorem row4708_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 1173 20 = true := by decide +kernel

theorem row4708_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 1193 20 = true := by decide +kernel

theorem row4708_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3114).kinds (stencil GateBits.models[3]! 4708).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad row4708_addresses 1213 2 = true := by decide +kernel

theorem row4708 : Transfer.Receipt (stencil GateBits.models[3]! 3114) (stencil GateBits.models[3]! 4708)
    beta1betaModes.m3114.bad beta1betaModes.m4708.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row4708_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row4708_window0 row4708_window1) row4708_window2) row4708_window3) row4708_window4) row4708_window5) row4708_window6) row4708_window7) row4708_window8) row4708_window9) row4708_window10) row4708_window11) row4708_window12) row4708_window13) row4708_window14) row4708_window15) row4708_window16) row4708_window17) row4708_window18) row4708_window19) row4708_window20) row4708_window21) row4708_window22) row4708_window23) row4708_window24) row4708_window25) row4708_window26) row4708_window27) row4708_window28) row4708_window29) row4708_window30) row4708_window31) row4708_window32)
  rw [row4708_length]
  exact h

end Seven.GateSheet.beta1betaTransfers159
