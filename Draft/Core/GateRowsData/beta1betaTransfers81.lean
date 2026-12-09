module

public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers81

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2980_addresses : Array Nat := (wordBlock 11 60 0x7ccf946e2b9570f619cb3858ab114a33766cb81d982b182b0d610c966acd0163ec5a20796c019010b2d60ac0000d21a0b406f0afd5f070168cfd9f3eb1baaf55e33d6784382ab1a576ae99db3a21eec9ff319 ++
      wordBlock 11 60 0x1620f1f8bf0088fbdf73fb7f4b557c8135fc025708075ceb9800c177c8f8d72ae4718f89f0af15e036016be07bee8177aee534f79ee8805dabb05abdc7b636df6857636db81d8565d6ba821bda7b2e8574ae8 ++
      wordBlock 11 60 0x1cdb5b0b6000c009e2394726d7daf110724e443f02e746d75ae39071eccc59b696d0b31fe0641641adc738d612d9db303f0b0e69ccb086cad91cc3970fea55fcbf807afddfb3c3744fd5fa06a708fcdf9097 ++
      wordBlock 11 60 0x68a484900c8656eb5d602a24ca6dd5baa0ceea5d406674ee9834ba5748d1d8c3b1760ebdd70c361ec3822b0d6190382a0f018ec2d8531762ca858ab14830ff462313624c45883636c4a81cb395600091bab82 ++
      wordBlock 11 60 0x184251abc1f0ea3f20a85a602d59bb41e08e1d07d8156e0165aac1d0f43ea0a35b8381e47cb5a8361e07c05c7d2c09acb778341183b8fe028fa1eb0d06b10803b0fd0e4c782d8651d63d5cf082102fa8748ea ++
      wordBlock 11 60 0x19cb65839360350843d85d10a211e8c2a140351e842913e34dc50bd79f0a04f0d273a2f169b7c79d09c368a41a2099670bb5a4df5e6c260d828c6b825738f4e128a21ace2de942b142355a984b18c20e068be ++
      wordBlock 11 60 0x1ce3a16d2fa698f24260cd2780857182f696f202913b5b6beda53c70a23309d020686d41e3050272cc81934f78a13c9c33169cf2c27137062d11a6bca09a4f61107c082f081803923a4a80581603e0280dbd4 ++
      wordBlock 11 60 0x5503b8768d97cea9c9f2a3138e00530865e8a704a8ec5e60f84e87d14e17843bff12c12495aa6544120090170220a006bd519ed48252ff702434060ba23e4781101003a09c0e3510a708c39ad67062a407833 ++
      wordBlock 11 60 0x15a2395690252ebf1832f86fc0a582af7798f5dcf89270adfd5636b0d04b46d1407684905f912258b509fb6c54822091911114aac378407362247f86e554a596badd60606165304552b7164c248330587a40f ++
      wordBlock 11 60 0x200bf4818de590a607b11358e32c4daae53ab3d8f8c024a2b0468f1156dbc4600382617c5508b5a0ca994ab4161048312a5122c9c57b6a12100159105650c8990b2015cc9a088611e623d92c100c03c992323 ++
      wordBlock 11 60 0x6e4a0713b876eed9973bc06c49ddd9071c2dc5da8631264187010c63abc8733bf56c4b9e010b1ca45558ab014aa786537a5bc08db9b496a8cb1a31226f2b7d57b7b6e81c5a111420231421104068c706f8f7 ++
      wordBlock 11 60 0x2664697ac0a0743bc993c158c4655a8a881302098acd230015c40b61344c1c3c061322e48bc0570d0104c0b880700a00c0725e4589a91c214b8872004252cc01abbe5664259783853e38db93bd77442196bb9 ++
      wordBlock 11 60 0x8a52ea84d5938951ce51b2a3270e9e4378a3386d31b04932e52a53b363142641a49b467cbf1929812e2a4541b131f64aa2246887d0845889f31e5bd40b907862726a96c8fa9fab7268e245ba99236bda0640b ++
      wordBlock 11 60 0x98518a32463ad1584f9a1187c9f21ea3d9830f2dd59c8770e91e439ac50e0ffc334d341277c328636692e9b386116617c2e4d166e169fe89b10a5aa0fadb65cf7a0ea7d3babf97f4ed14d3f4b48594f4c047e ++
      wordBlock 11 60 0xa614be9759e4194b69652bb49612b54499c8a14c144888e77d294463c11168bc449cb10e2fc618c09eab3cf08e51d239d668df1c638279acb67635c6d8d880237564416530da4688d51a6b19818cb19e33569 ++
      wordBlock 11 60 0x41b2624bc9949b3a255caa95939cd7ca894f2a6d2ced94b292534eca3128a50ca349d3ae4fc9e9413aa95529a515aed1ce6a4d49692253a4f688d715230716a91d22a436869051fa3c7c6d0533a654c4f859f ++
      wordBlock 11 60 0x48b38cdd502ae26413a9664c29114027f29a7c9305a74871e50c507a10a2143d8c3528a12fa1c48540ebe57b2cb33932c78437319245794c891e6697baf47d21fa8689497a1a49b935272b627d93b3a4be957 ++
      wordBlock 11 60 0x9ef2ba7b1872b1430e85bcb7699d331ad3ee618f21fd3d53fa7e971ab67f258985a3a7a6dbd9843b3f2db1c14945c0fd9e84ac9567d1fa3cf560bccfbaed5d6ba573ae498e3bd7843453d23476aee864a7262 ++
      wordBlock 11 60 0x9be6aac154d9b065aae189a69518a5d8b90089a7058e44b60d1bc96b1e88cbd1424491314628a3a26ecf5a6c4f142945a894d71565f27728312e5e95a4f67e4f356e9606127acf49e73e4fc4af9f0620ac9e5 ++
      wordBlock 11 60 0x8ff172484d1a1f618cc2365045b6c018a9233428758533c8d54096c9ad434ce96b9673568999c2d464e7f98d322540a1cd4a2466cb4c829a7444cd1689646326951033259cc5cd932f46a40a278ba95d1c58d ++
      wordBlock 11 60 0xa706f2d895d906a429b9c08bc9c2bf5b0b5d6b547d35b586fcaa26fb576aad4d36b5e6f8a995c51c9bac098eafb6a0f621e404806dfa393a8a34dea6db1161d042075269ced94942dd6cd2c4d732b5bea1221 ++
      wordBlock 11 60 0x390a0e4722ab692eea4d1b3a523519cc3a9874e8e5ca9248eadc4dc99f231194ad42d2fca51c6a9724ce6dc0b96716dc9f6356828c79e347e7b8fad8a41278a2bd433da51220c408aca493924f5233c538955 ++
      wordBlock 11 60 0x28f0da1ad4490b57aca5be39680d1716491764d1696345255ab821444051aa548ab248b0b147b427226aed91b7a7310222b2c366509488b208c4b047a90f6591815f90d6551795e42aa12ad5cc38e5f0a29ce ++
      wordBlock 11 60 0x4b45de711b5a9f710ee9769bd41aa75c334c7712c975997552e11db2e94e8dc553b82768b9d39aa571cec97236f36e8b1a02de520d29a1aae75a2dcca3593152e25147685d20a744997252da504812f2a2a4b ++
      wordBlock 11 45 0x206aac75502cf28a865264cc4aaa77a47c843731f0a8c7535142e8ad5f39f406661a3ac1450d1500aa3718ec17839256eda9b63845266ed05aa1714d39d7).toArray

theorem row2980_length : List.length alpha1betaModes.m1069.bad = 1485 := by decide +kernel

theorem row2980_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 0 100 = true := by decide +kernel

theorem row2980_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 100 100 = true := by decide +kernel

theorem row2980_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 200 87 = true := by decide +kernel

theorem row2980_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 287 70 = true := by decide +kernel

theorem row2980_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 357 59 = true := by decide +kernel

theorem row2980_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 416 53 = true := by decide +kernel

theorem row2980_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 469 48 = true := by decide +kernel

theorem row2980_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 517 44 = true := by decide +kernel

theorem row2980_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 561 41 = true := by decide +kernel

theorem row2980_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 602 39 = true := by decide +kernel

theorem row2980_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 641 36 = true := by decide +kernel

theorem row2980_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 677 35 = true := by decide +kernel

theorem row2980_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 712 33 = true := by decide +kernel

theorem row2980_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 745 32 = true := by decide +kernel

theorem row2980_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 777 30 = true := by decide +kernel

theorem row2980_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 807 29 = true := by decide +kernel

theorem row2980_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 836 28 = true := by decide +kernel

theorem row2980_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 864 28 = true := by decide +kernel

theorem row2980_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 892 27 = true := by decide +kernel

theorem row2980_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 919 26 = true := by decide +kernel

theorem row2980_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 945 25 = true := by decide +kernel

theorem row2980_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 970 25 = true := by decide +kernel

theorem row2980_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 995 24 = true := by decide +kernel

theorem row2980_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1019 23 = true := by decide +kernel

theorem row2980_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1042 23 = true := by decide +kernel

theorem row2980_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1065 22 = true := by decide +kernel

theorem row2980_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1087 22 = true := by decide +kernel

theorem row2980_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1109 22 = true := by decide +kernel

theorem row2980_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1131 21 = true := by decide +kernel

theorem row2980_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1152 21 = true := by decide +kernel

theorem row2980_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1173 20 = true := by decide +kernel

theorem row2980_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1193 20 = true := by decide +kernel

theorem row2980_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1213 20 = true := by decide +kernel

theorem row2980_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1233 19 = true := by decide +kernel

theorem row2980_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1252 19 = true := by decide +kernel

theorem row2980_window35 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1271 19 = true := by decide +kernel

theorem row2980_window36 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1290 19 = true := by decide +kernel

theorem row2980_window37 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1309 18 = true := by decide +kernel

theorem row2980_window38 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1327 18 = true := by decide +kernel

theorem row2980_window39 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1345 18 = true := by decide +kernel

theorem row2980_window40 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1363 18 = true := by decide +kernel

theorem row2980_window41 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1381 17 = true := by decide +kernel

theorem row2980_window42 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1398 17 = true := by decide +kernel

theorem row2980_window43 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1415 17 = true := by decide +kernel

theorem row2980_window44 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1432 17 = true := by decide +kernel

theorem row2980_window45 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1449 17 = true := by decide +kernel

theorem row2980_window46 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1466 16 = true := by decide +kernel

theorem row2980_window47 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1069).kinds (stencil GateBits.models[3]! 2980).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad row2980_addresses 1482 3 = true := by decide +kernel

theorem row2980 : Transfer.Receipt (stencil GateBits.models[1]! 1069) (stencil GateBits.models[3]! 2980)
    alpha1betaModes.m1069.bad beta1betaModes.m2980.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩,row2980_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row2980_window0 row2980_window1) row2980_window2) row2980_window3) row2980_window4) row2980_window5) row2980_window6) row2980_window7) row2980_window8) row2980_window9) row2980_window10) row2980_window11) row2980_window12) row2980_window13) row2980_window14) row2980_window15) row2980_window16) row2980_window17) row2980_window18) row2980_window19) row2980_window20) row2980_window21) row2980_window22) row2980_window23) row2980_window24) row2980_window25) row2980_window26) row2980_window27) row2980_window28) row2980_window29) row2980_window30) row2980_window31) row2980_window32) row2980_window33) row2980_window34) row2980_window35) row2980_window36) row2980_window37) row2980_window38) row2980_window39) row2980_window40) row2980_window41) row2980_window42) row2980_window43) row2980_window44) row2980_window45) row2980_window46) row2980_window47)
  rw [row2980_length]
  exact h

end Seven.GateSheet.beta1betaTransfers81
