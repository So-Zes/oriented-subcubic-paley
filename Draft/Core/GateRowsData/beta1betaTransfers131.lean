module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers131

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3690_addresses : Array Nat := (wordBlock 8 60 0x302727315147a7b90918e8f8c8d6160787901008b8a20216f6e6d6c71706869292889889b9a1e1f666786871312999824256b6a171684851d1c9796 ++
      wordBlock 8 60 0xadacd2d3bbba767711109594595822230f0e5f5e0d0c828357561b1a0b0a81805d5c65640908939219187f7e7d7c6362070674755554272605045b5a ++
      wordBlock 8 60 0xc2c32f2ededf3a3bc0c1c8c92d2c9f9e4041bebf4c4dc6c73c3d9d9caeaf4a4bc4c5d6d73839bdbc2b2ad4d53736dcddabaaa9a8b9b8b7b6d0d1cecf ++
      wordBlock 8 48 0x4746cacbe2e33534a7a65253cccd3e3fe0e14849a5a4b5b45051d8d93332a3a23031b2b3dadb4445a1a04e4fb1b04243).toArray

theorem row3690_length : List.length alpha1betaModes.m1301.bad = 228 := by decide +kernel

theorem row3690_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1301).kinds (stencil GateBits.models[3]! 3690).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1301.bad beta1betaModes.m3690.bad row3690_addresses 0 100 = true := by decide +kernel

theorem row3690_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1301).kinds (stencil GateBits.models[3]! 3690).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1301.bad beta1betaModes.m3690.bad row3690_addresses 100 100 = true := by decide +kernel

theorem row3690_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1301).kinds (stencil GateBits.models[3]! 3690).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1301.bad beta1betaModes.m3690.bad row3690_addresses 200 28 = true := by decide +kernel

theorem row3690 : Transfer.Receipt (stencil GateBits.models[1]! 1301) (stencil GateBits.models[3]! 3690)
    alpha1betaModes.m1301.bad beta1betaModes.m3690.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩,row3690_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row3690_window0 row3690_window1) row3690_window2)
  rw [row3690_length]
  exact h

def row3700_addresses : Array Nat := (wordBlock 11 60 0x13826c4d0992bc5747d0f911021cbf1823025fcc0349694bf17d8db1b8648c880b014c3986afa5f256cae19031e0240432a65601c0331e63abe17b8e11c4560ab805008d65ac003004dc9b8801000d69b9b2c ++
      wordBlock 11 60 0x2e65c8b89702dc5b4b616f1b4365a6b4e0f21e99eb3e5c0b7d9832f2d65a8b49682cc594b2167690d1c0780e6c2d89afb600f01dda7b516a0b796e95f2c458cb09600ea1d99732d5a2b400680c66acd9c1381 ++
      wordBlock 11 60 0x2364708f11d05e0c08610b28850ca11402824688c9142263e07bae45c6428849792f85f4bd97a1b035c7b0f5630c5d69ad22e85e0bb9752ec044080aa1522b0559122222784e87c0f6b897095211422484107 ++
      wordBlock 11 60 0x1f64c89813125c4bcc51890640c59fb405d0b9c9692c2564a49501502840880b6c6d6b99728130241582a9222424909192023ebad750d42003fc2104121c434a614b294524a314529051db1b64708e0c6e8de ++
      wordBlock 11 60 0x1dc3b42687e0fabc86a8ec1d6538c1b0c616630c5af15e03f87eb6e6da4fc9f13d2784e49c13b274c0980afe5fa05c0b0660ca1602b834066bbd770440864dc9a9362664d19db3c64eca594321644bb5760fc ++
      wordBlock 11 60 0x9e650c9883108118228be17a2f05d8ba12c2541008c1163a87484e610c1c740e7628c4d9bb38646c90730e5662cc992b261acc19828e41c6534780ef13025da5b4c6d4da4510a114027c6f8e01001fc4708d ++
      wordBlock 11 60 0x14a21842892122340670cf19a3316cad80b21702d85a14828c2a0530700dc2404712023c648c8196328628c418e3196bad6308e01bf83606ade9be37b186304610c017edd5ba2d55a8cd199b656cc14828850 ++
      wordBlock 11 60 0xda4401f03d0d81ac68ae92a0618ab1551042057b2f51722e05b8b616ac118181d038550a9b1c6360ec1e3546aa2c8588b41662b8568b015ec698cadb5b4c598a81b0340e41d3526a6bd1798190302a0538a6 ++
      wordBlock 11 60 0x6e0dbc4982404634c790f12a2b70c410f686d1035069600bfdaf35d682d083406729e6159031f6fcdf4320630c4184ac95a0c017c2003f09812c3a0730bc1740f04a0921c838b686ced6dae0700ded5dab06e ++
      wordBlock 11 60 0x3606bcea1d34788f5d039f776ef1fcbfa620c3c110211a4de5bc18722c4540f82e05a4108182c056251893110540a5a334523045d85309672ce89292625049cc718d05009c831051e83cdc338504c095bbb76 ++
      wordBlock 11 60 0x44a89113a264e89d4fd1f978ef21d5bac40c8153626d3be78122a4483306a09c1481d03603c0847c8fde2bc6752ea953aa87f6ff0de1bb3ba77a14c2a84f0a0eb1d57ecfd4fc1f78450860e41b74eea1debbe ++
      wordBlock 11 60 0x42c85565aca592b3163ac87e8fcde1bc4552aa90220356aad93f27d4f89fd62ac64ec9ddf93f14c498dd6bae4dc9bd59ab437c6f521a427caf99eebde3646c5edbdc7e0fbde4bca4c0985f1be4744e850c217 ++
      wordBlock 11 60 0x4148252c2594af0ae1639c73692124a82506a01409d73b09c138a9a536a65e9bd452ea614b3bf780a514aa644caa4949c09814ec9d8a90522a3e05c0c760ebd46a8e508a154428650e99933a724e6a754f29c ++
      wordBlock 11 60 0x416e69ccb9071e8c519230718e2cfe1fb4aa95a0ac16730e5ce09c242484507a10480905042074a6951293df7c0f39e6a504a293e00c0249a939263fd7fcf85f13cc79692925a5a4b685109a1b434864ff1fd ++
      wordBlock 11 60 0x59a7b8f69ec55aab950aa27ff00216c2e3c2788d019f45c8bd1622d4007fd1522b4508a5e0bc23686cced9dc83f080ec9da83b079d9bb480b01911a22440884cc19743e8790120141c8351a2354668750e20c ++
      wordBlock 11 60 0x4d49ad2f25f73ce74e39c9390e39c6b8870eee5dd1eb3d47a5d1ba43d079d4faa084d095f5bec3cc795f3be8728e4cf19e457aaf95dabc36a6d8fb1f53e8aad561f33e508e123ed7dc7c4f81ef57eb01672cf ++
      wordBlock 11 60 0x4748edcb39534268cd1392722e29c49c4386718e2a5c4bae95d31b9374f5dec2784f29a134bd17a4fa5f51bf380668cc9ce39a740e79b7370f65ed23646e9e93dbd079f00e0228b518a254519632a728e61cb ++
      wordBlock 11 51 0x103e08238472ee1dbc178309192399e33a6b0d59ae35aed9dabd57acb0d622c1584670cdab95746a0d51a9562ac952aa634a690d39a6546a91fbbf856eae157ab0823048e91d1).toArray

theorem row3700_length : List.length alpha1betaModes.m1311.bad = 1071 := by decide +kernel

theorem row3700_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 0 100 = true := by decide +kernel

theorem row3700_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 100 100 = true := by decide +kernel

theorem row3700_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 200 87 = true := by decide +kernel

theorem row3700_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 287 70 = true := by decide +kernel

theorem row3700_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 357 59 = true := by decide +kernel

theorem row3700_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 416 53 = true := by decide +kernel

theorem row3700_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 469 48 = true := by decide +kernel

theorem row3700_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 517 44 = true := by decide +kernel

theorem row3700_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 561 41 = true := by decide +kernel

theorem row3700_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 602 39 = true := by decide +kernel

theorem row3700_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 641 36 = true := by decide +kernel

theorem row3700_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 677 35 = true := by decide +kernel

theorem row3700_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 712 33 = true := by decide +kernel

theorem row3700_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 745 32 = true := by decide +kernel

theorem row3700_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 777 30 = true := by decide +kernel

theorem row3700_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 807 29 = true := by decide +kernel

theorem row3700_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 836 28 = true := by decide +kernel

theorem row3700_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 864 28 = true := by decide +kernel

theorem row3700_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 892 27 = true := by decide +kernel

theorem row3700_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 919 26 = true := by decide +kernel

theorem row3700_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 945 25 = true := by decide +kernel

theorem row3700_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 970 25 = true := by decide +kernel

theorem row3700_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 995 24 = true := by decide +kernel

theorem row3700_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 1019 23 = true := by decide +kernel

theorem row3700_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 1042 23 = true := by decide +kernel

theorem row3700_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1311).kinds (stencil GateBits.models[3]! 3700).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad row3700_addresses 1065 6 = true := by decide +kernel

theorem row3700 : Transfer.Receipt (stencil GateBits.models[1]! 1311) (stencil GateBits.models[3]! 3700)
    alpha1betaModes.m1311.bad beta1betaModes.m3700.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩,row3700_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3700_window0 row3700_window1) row3700_window2) row3700_window3) row3700_window4) row3700_window5) row3700_window6) row3700_window7) row3700_window8) row3700_window9) row3700_window10) row3700_window11) row3700_window12) row3700_window13) row3700_window14) row3700_window15) row3700_window16) row3700_window17) row3700_window18) row3700_window19) row3700_window20) row3700_window21) row3700_window22) row3700_window23) row3700_window24) row3700_window25)
  rw [row3700_length]
  exact h

def row3708_addresses : Array Nat := (wordBlock 7 60 0x1c3d6ac64ad50c1aa540b14d5a09110a0c4873a6b34e988114a9038662c028478f65cc9329dba72e1fc00608080911dbb68b1a84f ++
      wordBlock 7 60 0x346eb55bd77c79bf811a2a94ee5bcfa366dd3a90a0a547b77cd96d59b15f263c5875962e60cf4ebcb99227e8a15fa74e1f3cf97ae ++
      wordBlock 7 6 0x376ff7f38f0).toArray

theorem row3708_length : List.length alpha1betaModes.m1303.bad = 126 := by decide +kernel

theorem row3708_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1303).kinds (stencil GateBits.models[3]! 3708).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1303.bad beta1betaModes.m3708.bad row3708_addresses 0 100 = true := by decide +kernel

theorem row3708_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1303).kinds (stencil GateBits.models[3]! 3708).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1303.bad beta1betaModes.m3708.bad row3708_addresses 100 26 = true := by decide +kernel

theorem row3708 : Transfer.Receipt (stencil GateBits.models[1]! 1303) (stencil GateBits.models[3]! 3708)
    alpha1betaModes.m1303.bad beta1betaModes.m3708.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩,row3708_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row3708_window0 row3708_window1)
  rw [row3708_length]
  exact h

end Seven.GateSheet.beta1betaTransfers131
