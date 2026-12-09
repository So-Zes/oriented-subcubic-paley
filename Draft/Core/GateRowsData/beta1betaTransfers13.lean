module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers13

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row363_addresses : Array Nat := (wordBlock 11 60 0x92d0ce4bc325fec029cc5286939dc8c9886b26580b02a1cc49c9ad15a4e79cfb1e74b43ec62cb598e9dd43a95c6b9197b3075545eccaf15e6bc991b90695556d5cd2afd2ca9a35570aef5f45ac61acfa69d56 ++
      wordBlock 11 60 0x5dabba60c518e10edfa5c0a14d65b24188e34c20cad45ab09212ac9594dd9bac268ef4ee142e05c2b8a1542b5fabf9b5c3ca16bbd783f371b4969350ca26d25c735a8b34363ac789cb399c7c2e8f75a9d6bae ++
      wordBlock 11 60 0xb6d5fd8d588b24caed857a7176e2015b9b74c458a403852d21c95bb8b0c8ac0b1cb1565196dbcb04c76c5d955becbadebf0b6f422374ad95d1e9c643aa12fc637bc28ff2064e3f281f2767242c85b6fadfc39 ++
      wordBlock 11 60 0x7fef3204c95980b1d6440a816f65ed40c93730e08aeb5d8be97e2fb79f112b43478d91156eade7dad1989d80636da1d24008e741ec4c4764964df74e36596c636b8ab65491e0d69b66fbeda5796b10e2dac01 ++
      wordBlock 11 60 0x846c95f5cde8aaeade74b57952f9ebcdf9dcbaa564e06873865b3cb97ef62714ef9b8e25a2469aef5e2493ec93ec427acf792703607516acd59da2baca316be35443884b6d6e58d8a11ae4a3f759cb3de03fe ++
      wordBlock 11 60 0xac0d8a975376e750ab0b9dac4d8e97d386e950eb1af9ac9579a0d069acd0a6bb87841361d7cb4640f26044219232f688c497ad365faced711596bb3579b56b987c3195736e59bc8978f566acec845375d83bf ++
      wordBlock 11 60 0x5acbd56839472b3ed632d75ccf71bcb32ab0cfdb0b9a76505e3447ea5b0f9b2d366e4ddea0d596816b6913be88356a483e9ab6e6eae30e955352aeb60a594d5b8d40aaed59ce36670cfdaafc57824daa91bea ++
      wordBlock 11 60 0x7cb332bab5386f6aa66cb089eeedf34cf778f9e684b167ac31aa35fa572a5b853a9a2da66751d9f0cc62d4a56f10da7cc4aae3209edc2f90712e2dc3f899172422cd7f0fe642ac45cabd27d45d5a706a0dac5 ++
      wordBlock 11 60 0x9e2be279ca883d292643389e907e64c8e66ec227b339b4519a90bb788155247be393d68ed2309675696be44e706c299dda7ae8d49dc3c7976f52615a879ac2d9e5a9afb69a82c678f3329c23b97c932ddd480 ++
      wordBlock 11 60 0xb0ecaacc5536435419ac88912c19e24059152e250bd19d3455744f066d68583ca783b28a63cf295ec7de1c0483921e5bd10890f422a4c69d0f160348b972f4a084ea76d231f14a078d01e46cba946f4e75ae9 ++
      wordBlock 11 60 0x8f947dcc51b7c1516a54636bb056325296dd09e9f35e82d1969551c6df4fd6d5465ef5b1ccd4b7bf4128954c668d3a3a37fa9b53a4334f70153d8243094d3169944d6a0e06a8be16a2e0aa953360b481dab19 ++
      wordBlock 11 60 0x74d641943fdb40c0e80d146674098c3a3a0761ab85915b365d94ae7b38df22fd1e72eece8cd44a92f763035c829186943b4a34db64d53d7bd3117b56b6b6e59d8c138bd1f693c3da62db229d3ca90d363137e ++
      wordBlock 11 60 0x2f45d8d008403e6a1590d92643684293310c36c9a4fd6f4d2d8b3a19fd612b6c76b1eb62cb3276f751eb934c7f75bacd59e9ff5ed8ab67740fea394fcb0711ac73268ad676b9bfcadedf6cdd9f62ee8a80585 ++
      wordBlock 11 60 0x184348b9162460691324e040668cc95e2dc71c871ed3226944695f2b43889e1901c6238c91610a61740919352a04c340670e6058d1a990325808321a3ee88c9881c44e9745a1652845ac6c0182e07704184b ++
      wordBlock 11 60 0x4d29d4c6a6a13609d358281f62e85c8bb2183281702f22444c8a1153428787007527269d360bf1ec8e9189224da9d81e18e4909b8f626832e660d118f116a2c5e2c31c28349d2294184ec4620e1ee01507a3b ++
      wordBlock 11 60 0x2b029c059593742dc0a0c902a5b4e58ea1d20746f13843085c2917b48e98879a3745c7ac8fa634e6631321b04ca09475a6604c1007a0042f082d1c2841f48bc9026727a9d04d1403169847aa391708c06f921 ++
      wordBlock 11 60 0x56a5515e83b0a02542f909210428318640ca1984e09d2d86708f1351123b4ba2be21e555452bf0b6a4c85a7d0e2a809b2c012cb042e2944fc1c950ac205a97d5e05148c9810a88a42c894ab8dd2e68289b956 ++
      wordBlock 11 60 0x14a6e0279ae18e798fa08814c6e4d78c83ce7d44ca083d00b1049c63d20dcf51e456816548a7b0dea792f2b645aadc2d093152044b198a380a482f27c0e01d14fab80744fd448b62ccae4a9aba1284455d952 ++
      wordBlock 11 60 0xc21a54c27a3bc71483a1b3be0d0311e01466d8d60c53c27c9598351483e40515136e845208bd35a318f10ec3e60ac9f2073c6818ee83609a130270b517c1b86e1183ca87c1e83e1ca398738e82e289043860 ++
      wordBlock 11 60 0x4de0e124a021043c40120346a4700f271408850829304383c801a0546c8fc8ea720729281224048a9312e0234b65a0ce97c3481d9101431965c8fc124450278d88aa180728720ee4643f08811949a1042a28c ++
      wordBlock 11 60 0x1ae59ca70a101053cda1be1867c04c1c925e0ccdf9c439a76c510092a06d46201b3e20c8ed02147c12909a444969641103f1e0004bb9ff468a0d1611b34c969381895102ccb22b1400804778003fc8cd1e91a ++
      wordBlock 11 60 0x8c4b03faac28a51d5704725a201579481ac4b8240815609e5438b155a124bca434b00c0ae1bd386410e61d82940c4500f800e52cd9a104786ac6121d3b27bca61fd13e018a49b2378304f7097390534ae8b2 ++
      wordBlock 11 60 0x160655512a62886113f85501a6054686a5340a54b0d4088614cb07d336a0543092546aa0c305701e61d4786c02ea71410580206214806d53a0a94b89154e40d3c22125695d09222552114ba87e554aaca30d5 ++
      wordBlock 11 60 0x849092999433c73ce80ac1a07443c84335267c3d2a415a504689d23f44a4fc8ae1a47503d92a0f86a8fd9d53f82bc699d6382404e985611e2a0071623046ed472770d65bd4daa53844090c9d7306a0142890 ++
      wordBlock 11 33 0x24f1568a8b48cc39c5f83b95b2d49407e8cd24a9447f1f624c948be8ce0f05fd2a0ff24e954800cf25095915980).toArray

theorem row363_length : List.length (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) = 1473 := by decide +kernel

theorem row363_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 0 100 = true := by decide +kernel

theorem row363_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 100 100 = true := by decide +kernel

theorem row363_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 200 87 = true := by decide +kernel

theorem row363_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 287 70 = true := by decide +kernel

theorem row363_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 357 59 = true := by decide +kernel

theorem row363_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 416 53 = true := by decide +kernel

theorem row363_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 469 48 = true := by decide +kernel

theorem row363_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 517 44 = true := by decide +kernel

theorem row363_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 561 41 = true := by decide +kernel

theorem row363_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 602 39 = true := by decide +kernel

theorem row363_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 641 36 = true := by decide +kernel

theorem row363_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 677 35 = true := by decide +kernel

theorem row363_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 712 33 = true := by decide +kernel

theorem row363_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 745 32 = true := by decide +kernel

theorem row363_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 777 30 = true := by decide +kernel

theorem row363_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 807 29 = true := by decide +kernel

theorem row363_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 836 28 = true := by decide +kernel

theorem row363_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 864 28 = true := by decide +kernel

theorem row363_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 892 27 = true := by decide +kernel

theorem row363_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 919 26 = true := by decide +kernel

theorem row363_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 945 25 = true := by decide +kernel

theorem row363_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 970 25 = true := by decide +kernel

theorem row363_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 995 24 = true := by decide +kernel

theorem row363_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1019 23 = true := by decide +kernel

theorem row363_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1042 23 = true := by decide +kernel

theorem row363_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1065 22 = true := by decide +kernel

theorem row363_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1087 22 = true := by decide +kernel

theorem row363_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1109 22 = true := by decide +kernel

theorem row363_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1131 21 = true := by decide +kernel

theorem row363_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1152 21 = true := by decide +kernel

theorem row363_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1173 20 = true := by decide +kernel

theorem row363_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1193 20 = true := by decide +kernel

theorem row363_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1213 20 = true := by decide +kernel

theorem row363_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1233 19 = true := by decide +kernel

theorem row363_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1252 19 = true := by decide +kernel

theorem row363_window35 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1271 19 = true := by decide +kernel

theorem row363_window36 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1290 19 = true := by decide +kernel

theorem row363_window37 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1309 18 = true := by decide +kernel

theorem row363_window38 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1327 18 = true := by decide +kernel

theorem row363_window39 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1345 18 = true := by decide +kernel

theorem row363_window40 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1363 18 = true := by decide +kernel

theorem row363_window41 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1381 17 = true := by decide +kernel

theorem row363_window42 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1398 17 = true := by decide +kernel

theorem row363_window43 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1415 17 = true := by decide +kernel

theorem row363_window44 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1432 17 = true := by decide +kernel

theorem row363_window45 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1449 17 = true := by decide +kernel

theorem row363_window46 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩ (stencil GateBits.models[10]! 1090).kinds (stencil GateBits.models[3]! 363).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad row363_addresses 1466 7 = true := by decide +kernel

theorem row363 : Transfer.Receipt (stencil GateBits.models[10]! 1090) (stencil GateBits.models[3]! 363)
    (alpha1betaModes.m1090.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1090).kinds)) beta1betaModes.m363.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,3,1,2,6,5],[0,3,4,2,1,6,5]⟩,row363_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row363_window0 row363_window1) row363_window2) row363_window3) row363_window4) row363_window5) row363_window6) row363_window7) row363_window8) row363_window9) row363_window10) row363_window11) row363_window12) row363_window13) row363_window14) row363_window15) row363_window16) row363_window17) row363_window18) row363_window19) row363_window20) row363_window21) row363_window22) row363_window23) row363_window24) row363_window25) row363_window26) row363_window27) row363_window28) row363_window29) row363_window30) row363_window31) row363_window32) row363_window33) row363_window34) row363_window35) row363_window36) row363_window37) row363_window38) row363_window39) row363_window40) row363_window41) row363_window42) row363_window43) row363_window44) row363_window45) row363_window46)
  rw [row363_length]
  exact h

end Seven.GateSheet.beta1betaTransfers13
