module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers107

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3192_addresses : Array Nat := (wordBlock 11 60 0x630d1987b4e6b4d6d8630d62ac598f31f692ce19cb4c69ad45a0b3a6bcd7d9db3c67acb58cb1a636c719134a696d59b03616c4d4988311624c4d8eb14646c9192b2665ecc1a3b4866ccddaa35569ed41ae35d ++
      wordBlock 11 60 0x70ee6dc4b7a6dedd1b63656e0df5bf37c6f6d8db23676d0dadb73796eede1b8b726e6da5b536d6ccdd5bb37f700c9d9432a684c39abb43656cb198b3e62ecc999b536b0c819a32967ed01acb2165cd11a2b35 ++
      wordBlock 11 60 0x78ef21e4bca756eb5d63af762ed5dd3bb770ee5dfbbc77aef9d4bae760f09e1bc5788e89d33c6750f01d0ba474ae65ceb9a72ae59cbb9e702e09c338b71ae41c7b93728e71c8b92710e29c1b8470ae31c7398 ++
      wordBlock 11 60 0x800ffa0540c81703a0b3f27f4fb209c15828fb5f9bfb7dcfc1f03e77c2f89e6bcc7c6f41edbdd7c8f95efbd87aef99e73d679ef49e9bd47b8f79ecbda7d0f55f4bd1740f05cfba7746ed1d53b2766ed9dbbcb ++
      wordBlock 11 60 0x8530aa15c2c85b0de1c43a8770f21ec3e87f10220c428630ce194398870660e41a83b07a1041f84508612c2684efadf53f47e2fbe07c097f2fd5fb3f77f1041fe3fd80300a01c048110160340781b046093ff ++
      wordBlock 11 60 0x23a4648f9202444848710f2244408890c2164348991422c454820f51f63c0798f11e43d07b0f71f23e07d0fc1fa3f87f90220040c8090520c41c841092143b4770ef82f06e0c4238490c21a42e85f0d61b428 ++
      wordBlock 11 60 0x2aa4ccac1342a454caa1562464909312524e4a09713e2ae4a4979302644c49f94e280504a194225a4b09c139274540a894b29853ca213b26a518a294d29051ca51492564f09e92a26c4dc8b9182364688f11c ++
      wordBlock 11 60 0x2ce5a4bc97a2f65f8bf9852d45acb696c2f8600c316e2fa61cc418a312654ba175316658bb18c31a638c7970306610cb998320644b8992326650bb9782e45ccc09822bc580af9612c458cb215d2b2568ad95c ++
      wordBlock 11 60 0x336670ce99e33e680d09a23506a8dd1bd3566a4d19ac35a6b8d79bb37c6c0de1bf380704e11cc386734db9b134e698d91c438a740d99b438c71ce41c939472ce71cf3486d4db1a53706e4b799a332594b3168 ++
      wordBlock 11 60 0x40e86d10a224488950fa204088151320d420865051d23aa76cef1e83d47b4f91fd3dc7bceb1d83d67b0f81f33ec7d0fb9f53e27a4ee1e13f07ecfc9fa3f8774ef9e03c4768f19e43cc794f39d33a875cec9d1 ++
      wordBlock 11 60 0x4528e51d23b45c8bd21a4548e92124a464989352524b49e8f92224e47e90516a334688d51522b4608b11ba384788f503200446839049ff4347f905a0c41e8450921342885d0c21542c82100a024068710ea1e ++
      wordBlock 11 60 0x54aa594faa14ce98535a6c4ee9f936a7d4a896928a504a49a529a5b4b897932a6a4c49fd402714e49812ea564aa9612ba644be965332784f29b937a634f49a1382754ec9ed3e2734e88c918a4246c90114227 ++
      wordBlock 11 60 0x560ac959aba594b2d5ead45aab1d642cc59ab0d602d65aeabd632ce5b0b656d2a351ca8141281516a2944289552a0d532a7508a1d5428c51aa154328f544a914a295534a5d4c29953ca6d4e29d522a4149a92 ++
      wordBlock 11 60 0x5d6bc56faf8610c25742f25e6be57d2ec5f6bf18530b5e0bf580303608b9982ae05c2b8971aed60ebf97fb01604b91692d3568aad562aa572af167abf57cb0964ad055ab0568aae56eb1162ab5570ad95dab1 ++
      wordBlock 11 60 0x200480981402a0581f0430680cc1a8360820a01484408a0841102304a090130370700e8188270400c80280600e0200480a0160300680e00000401003008b6d6eadc5caba5752de5dcbbd7a3065eabd973af7 ++
      wordBlock 11 60 0x9c13c280510a61502a8690d01a82d0520b21f43f07f1002044106e0de1702e86b0d81ec4186d0cc19c3e01b0340700e82c09005c1c82e05a0bc1804203c1240f8180320a81583b0780f41f84008c11c07811 ++
      wordBlock 11 60 0x14e2985f0c71502b8670bf180308608ca14230c620c51442444908d11e2144308e11422c44087118224498900b6180310610c6190390760ac1cc328840f01dc3c87a0ae1602f05f0e01c43a0750941302584d ++
      wordBlock 11 60 0x1c2390728d71b23606d8da1b8374678d01aa344690d31ac3505d0bb1782f4630a01962e05b8c91902544b0971302504d0991582b4558b015e2d05a8b317226c4e09d13c2c45b09f1642a4550a3148330668a5 ++
      wordBlock 11 12 0x1be388718e61ce3a0748ea1d6378700ec).toArray

theorem row3192_length : List.length beta1betaModes.m1060.bad = 1092 := by decide +kernel

theorem row3192_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 0 100 = true := by decide +kernel

theorem row3192_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 100 100 = true := by decide +kernel

theorem row3192_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 200 87 = true := by decide +kernel

theorem row3192_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 287 70 = true := by decide +kernel

theorem row3192_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 357 59 = true := by decide +kernel

theorem row3192_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 416 53 = true := by decide +kernel

theorem row3192_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 469 48 = true := by decide +kernel

theorem row3192_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 517 44 = true := by decide +kernel

theorem row3192_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 561 41 = true := by decide +kernel

theorem row3192_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 602 39 = true := by decide +kernel

theorem row3192_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 641 36 = true := by decide +kernel

theorem row3192_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 677 35 = true := by decide +kernel

theorem row3192_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 712 33 = true := by decide +kernel

theorem row3192_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 745 32 = true := by decide +kernel

theorem row3192_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 777 30 = true := by decide +kernel

theorem row3192_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 807 29 = true := by decide +kernel

theorem row3192_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 836 28 = true := by decide +kernel

theorem row3192_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 864 28 = true := by decide +kernel

theorem row3192_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 892 27 = true := by decide +kernel

theorem row3192_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 919 26 = true := by decide +kernel

theorem row3192_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 945 25 = true := by decide +kernel

theorem row3192_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 970 25 = true := by decide +kernel

theorem row3192_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 995 24 = true := by decide +kernel

theorem row3192_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 1019 23 = true := by decide +kernel

theorem row3192_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 1042 23 = true := by decide +kernel

theorem row3192_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 1065 22 = true := by decide +kernel

theorem row3192_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1060).kinds (stencil GateBits.models[3]! 3192).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad row3192_addresses 1087 5 = true := by decide +kernel

theorem row3192 : Transfer.Receipt (stencil GateBits.models[3]! 1060) (stencil GateBits.models[3]! 3192)
    beta1betaModes.m1060.bad beta1betaModes.m3192.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3192_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3192_window0 row3192_window1) row3192_window2) row3192_window3) row3192_window4) row3192_window5) row3192_window6) row3192_window7) row3192_window8) row3192_window9) row3192_window10) row3192_window11) row3192_window12) row3192_window13) row3192_window14) row3192_window15) row3192_window16) row3192_window17) row3192_window18) row3192_window19) row3192_window20) row3192_window21) row3192_window22) row3192_window23) row3192_window24) row3192_window25) row3192_window26)
  rw [row3192_length]
  exact h

theorem row3195 : Transfer.Receipt (stencil GateBits.models[3]! 1063) (stencil GateBits.models[3]! 3195)
    beta1betaModes.m1063.bad beta1betaModes.m3195.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,(wordBlock 6 42 0x810165d45514124ce3cc28d2c7188245103a27a659268e08a17de71869d6d9).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers107
