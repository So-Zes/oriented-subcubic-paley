module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers187

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5274_addresses : Array Nat := (wordBlock 11 60 0x6dcdc1b63726dedc5b6b736f4dd9bc3746f6dddbcb756f8df5c137e700e11c1b7f702e15c3387710e25b33676d0da5b536b72ce5dcc399734e6dce39d73ce7dd03a1724e31c9b8d728e29cab8b720e39c8b8f ++
      wordBlock 11 60 0x7b8f91f33e87d4f79f03e27dafb9f93f17defadf83ec752eadd53a8758eb5d13a374ae9dd23a6786f09e03c177ef1de2bc6788f29e43cb792f31e6bb476cee1dd3bc760ec9debae77cecddabb7772eedd7bb1 ++
      wordBlock 11 60 0x8710fa1ec3b878ffdff40080300a01bfb7f4ff1fec1282705203c068090160740f81b0260640881502e08c107b2f61e7bce7a6f45e93d07acf51ebbd57e8fcdfc3f67eefd5fcbe37caf9df4bdd7bef85edbda ++
      wordBlock 11 60 0x88711222c4689f1422944d8971462744c8a71522ac588b315a2bc5a8b70560b41a83105e0cc1b8390760fc1e8410fe2042e861092134288550b210c228470be18c2584f0a615c2d86b0ca1b4338690e61bc3a ++
      wordBlock 11 60 0x29653cab9322664d09b13526e4e09c93b2744f09e93f27c5009812a2524ac9692f2624b09745c8bb18230c5e8bf18a31c648cb19a33c688d71b234c6a8e31ca37c708db1ce374748eb1da23c4889312a20c42 ++
      wordBlock 11 60 0x32e634a314528850ca4147284504b897a2f85ecbe9762f05c8ba1772f25ccba9512c0584b41542b4588b516e294538b19642ce548ac95e2d25b4a494d2be54cab15c2cc5b0b814c2a0560ae9552b6594b596f ++
      wordBlock 11 60 0x3b4614c21823065f8bf9813006b8d81b23726ccda9b735e6c4dd1b436c6e0cf9a133a68cd49ad31264ccc9a5314670d11a8358620c9198348638c7990322650cd19e34c6a8c318b32c654cd9a034e6acc398c ++
      wordBlock 11 60 0x41e7acf81f940681d009fa3f67c50b2184348710a21242a84d0ba19436874de1bb37c6f4ef9dd3bc770f09e03a474cea9d73b2700e11c7396724e21d43ac760df9c138a728e41c338c738e79cc39a744e81db ++
      wordBlock 11 60 0x4548b91ea2444e8d51ba394768ad142254528cd182314648f91fa41480790f29e23c6798f39e83d2878fb20c4207b0f91fe408820fa20d4227b4f99ff40a824fa9ee3f87f50520e3d47bcfba0240c800fc20b ++
      wordBlock 11 60 0x4ec9dd3aa4648e92124a4c49a93927a504a296d2924a4a89592c25c4c298d2fa534969552ba594ba989322604b497932a664ce9a53426a4d69b10fa204428892224248a90d16a2c45e8f111a264688d91c23a ++
      wordBlock 11 60 0x53ca5d4b2b055eac958aa0544a8555aac554a9154aa354cab956aa5550a9d3e27b4fc9f54027f504a053d279522a4149a9252aa5141a8650ea3546289510a3945a8551ea29422704dc9bd36a744e49cd38a78 ++
      wordBlock 11 60 0x5fabf97e2bc57caed5eac0588b095d2bf586b055cac658aad159ab656aae15bae05beb8970ae45c6b496a2d6594b31672d05a2b4d6aac9596b3567ad8590b5d63adb5b2b716d2de5baa6d4d299530a754e29f ++
      wordBlock 11 60 0x624c4d8ab14664ccd8b31862ec659331a638c7990322648c9d8db1d63ec8591b25652ca19532b65acb19733065ecc574aea5d6bb1772ed5ccb9573ae8602c0177af05e2bc979af85f2bd57daf65eebd17d2ff ++
      wordBlock 11 60 0x680d099db39682d0d9e33e67acfda234568cd1da4358692d65a534c69cd41a93546acd2da6b4f6a2d4daab576b4d6dae35e6bad7db03616c4d8db2365604c0d82b0461cc218330a61ec2583b0b618c4186b11 ++
      wordBlock 11 60 0x860741603407812427810040054120310721182600d02c05c0c0190440681b01f02808c1803808a12c0602605e070138330761202700f0500a41b82a0560481701b04a0c81d04709a0399a33566ccdd9d338 ++
      wordBlock 11 60 0xde1c43b0780e41d0370700b016c2c8610c6194338690d61582e85e0be180310640cc1a0350550b815c2d06d0d800c0100100001c0300500802c050090100f41f01307e1100f02d06a1002505002210421021 ++
      wordBlock 11 60 0x1502ac578b11522f05e8bb1722e85c07b0f41f43e0981342884e09e1402844d89d13e25c4c88911c240490940fe2044508c10e234478911261f84008811620c430841042144b0950a814c290510ee1e439875 ++
      wordBlock 11 60 0x184314620e81d437c708e31ca380710e41cc39c748d01b4370638c91963346a8d81ac34c6c8db18c320650cc1a835c670d119e3486f0dd14a298518a417e3045f0c01582c85a0b614e2a8570b015a2cc5a8b7 ++
      wordBlock 11 60 0x21a4488711022645c8c91b23a454879112284608d11c23c4588f9212404889292724c4a0919241d63b0768ee1ee3f8778f11e63d47c0fc1f43fc780f21e83d87c8fd1f6408801032024208490520e410830c3 ++
      wordBlock 11 3 0x4288590c).toArray

theorem row5274_length : List.length beta1betaModes.m4788.bad = 1143 := by decide +kernel

theorem row5274_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 0 100 = true := by decide +kernel

theorem row5274_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 100 100 = true := by decide +kernel

theorem row5274_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 200 87 = true := by decide +kernel

theorem row5274_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 287 70 = true := by decide +kernel

theorem row5274_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 357 59 = true := by decide +kernel

theorem row5274_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 416 53 = true := by decide +kernel

theorem row5274_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 469 48 = true := by decide +kernel

theorem row5274_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 517 44 = true := by decide +kernel

theorem row5274_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 561 41 = true := by decide +kernel

theorem row5274_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 602 39 = true := by decide +kernel

theorem row5274_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 641 36 = true := by decide +kernel

theorem row5274_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 677 35 = true := by decide +kernel

theorem row5274_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 712 33 = true := by decide +kernel

theorem row5274_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 745 32 = true := by decide +kernel

theorem row5274_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 777 30 = true := by decide +kernel

theorem row5274_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 807 29 = true := by decide +kernel

theorem row5274_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 836 28 = true := by decide +kernel

theorem row5274_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 864 28 = true := by decide +kernel

theorem row5274_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 892 27 = true := by decide +kernel

theorem row5274_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 919 26 = true := by decide +kernel

theorem row5274_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 945 25 = true := by decide +kernel

theorem row5274_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 970 25 = true := by decide +kernel

theorem row5274_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 995 24 = true := by decide +kernel

theorem row5274_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 1019 23 = true := by decide +kernel

theorem row5274_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 1042 23 = true := by decide +kernel

theorem row5274_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 1065 22 = true := by decide +kernel

theorem row5274_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 1087 22 = true := by decide +kernel

theorem row5274_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 1109 22 = true := by decide +kernel

theorem row5274_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4788).kinds (stencil GateBits.models[3]! 5274).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad row5274_addresses 1131 12 = true := by decide +kernel

theorem row5274 : Transfer.Receipt (stencil GateBits.models[3]! 4788) (stencil GateBits.models[3]! 5274)
    beta1betaModes.m4788.bad beta1betaModes.m5274.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row5274_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5274_window0 row5274_window1) row5274_window2) row5274_window3) row5274_window4) row5274_window5) row5274_window6) row5274_window7) row5274_window8) row5274_window9) row5274_window10) row5274_window11) row5274_window12) row5274_window13) row5274_window14) row5274_window15) row5274_window16) row5274_window17) row5274_window18) row5274_window19) row5274_window20) row5274_window21) row5274_window22) row5274_window23) row5274_window24) row5274_window25) row5274_window26) row5274_window27) row5274_window28)
  rw [row5274_length]
  exact h

def row5292_addresses : Array Nat := (wordBlock 8 60 0x4b434241404948454446473e3f3c3d2a2b2c2d2e2f303132333435363738393a3b88898a8c8b84838785867f7e80818274727573787679777c7a7d7b ++
      wordBlock 8 60 0xd181719161514130302050401000a0c0b070608096e706f716a6c6b6d69686765666463626061565758595a5b5c5d5e5f4d4c4f4e5554505153524a ++
      wordBlock 8 21 0x29281c1b1e1d1f20272621232225241a100f12110e).toArray

theorem row5292_length : List.length beta1betaModes.m4780.bad = 141 := by decide +kernel

theorem row5292_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4780).kinds (stencil GateBits.models[3]! 5292).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4780.bad beta1betaModes.m5292.bad row5292_addresses 0 100 = true := by decide +kernel

theorem row5292_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4780).kinds (stencil GateBits.models[3]! 5292).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4780.bad beta1betaModes.m5292.bad row5292_addresses 100 41 = true := by decide +kernel

theorem row5292 : Transfer.Receipt (stencil GateBits.models[3]! 4780) (stencil GateBits.models[3]! 5292)
    beta1betaModes.m4780.bad beta1betaModes.m5292.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row5292_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row5292_window0 row5292_window1)
  rw [row5292_length]
  exact h

end Seven.GateSheet.beta1betaTransfers187
