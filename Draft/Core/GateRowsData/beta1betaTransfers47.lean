module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers47

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row1044 : Transfer.Receipt (stencil GateBits.models[3]! 992) (stencil GateBits.models[3]! 1044)
    beta1betaModes.m992.bad beta1betaModes.m1044.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 7 60 0x80c2820005db274d19b86ad9cb756c56af60a152958b93a54c911993c7509f447101a3654a162e6088f204898e1a320c07ef5f3c ++
      wordBlock 7 6 0x58a101c486).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row1058_addresses : Array Nat := (wordBlock 11 60 0x87d0fe23c54847092134258250b2294538710e608c2a85704e1d43b83306a26c1c8370760841e83f08213c288530d61b4378290560741682f06205c0c81b02204c0a7fd01a01403808ffe02bfc80301dfec00 ++
      wordBlock 11 60 0x91b16237c708ff16a404819051b236c6e8e31ca3e47d8fd1764248390b17a2fc568c1186314578c719232c0f88d0861145187b1162745085b0be17441887102214448610f22644889312a25c318650ce1a44f ++
      wordBlock 11 60 0x95b2ba584af95728658c9c93b2aa54c9f96929a504a394b2a24f4a49312664d49b8eb1da3bc7891717248c668cf15644c8a91d24a344698d71aa4348f90f16e3cc7b8f5222484598e724e4ac9492d25e3a48c ++
      wordBlock 11 60 0x9ad2e2674f99c93965b4f29df3c679cf099f3ea5f4bf98d39a73ce89d33ee624c59bb2ee76cee9af2e66c4d998538671ce29d73b2754c898f32a64cb799933665cdb9b936a5d4df9c137a594b595928a53cb3 ++
      wordBlock 11 60 0xa3148e8e51da3d47e91527a5b46a9452aa3749a97d19a5741a8b4fda1344e8a50d9fd42e89505a1d43e88511a2b40682507a073fe8450aa01432814c39e92f27e4c09a3342694bd9833da7acf79f135269cd5 ++
      wordBlock 11 60 0x2fa5f8c81822f85ecc21882fe618c398a316648c298132260cc618e328588b19642ca598b396b2d05a4b516c2da5b8b79712e65c0b91742ee5d4bb1782f2600c498f2be580b0d24a534c292d2ea5948290d17 ++
      wordBlock 11 60 0x3cc79cf41e93e674cea1df3c078ce49e43ca6b8d69b53786f4df9b03666ace01b836e6e8dc9b63646ecd61b437c6c4d7999350668d4996340654cc1a133a678d29a434e698d199b338688d519733e64cc697a ++
      wordBlock 11 60 0x3f47ed0420941481d05a024027f4ffa063f080cfb9f940a7f9001fc3dc714e79d0382768ed9dc3ea728f79f03e27c8ea9d63ae760f59ea3d87b4e19cc396734e71c238871cec9e13c4718e89d2390774ef1f4 ++
      wordBlock 11 60 0x4e49cd29a744ea831182314328411f23d47e90115a2a4588b506a1b4228b91da0e43887517a3c42a8590a21a43e8791022146e83d11223464861092334688e90ba2444a89913a284528d51b2134708e5021f6 ++
      wordBlock 11 60 0x528a114628d4f89f54427a51e9f94b28349492d2624d4c498d322654aa9492424e4ae9612224348a91924a594b496d2e2414cc99d2826848491d34a4f4ba979352514d69b12b26d4a897d302614dc9bd38271 ++
      wordBlock 11 60 0x542ab5532b559cb3d68ad057aa9157ac7590a71542ca54eae55d2c4530a654baac59aaed5e2c6534a6d572aa56eb2d5fac0592a754f28b524a4d3ba85512a393c279500a0548a8650e9fd4529052a9d93da82 ++
      wordBlock 11 60 0x5ccc3186ade5d0bd97bafc5acbb57fb01604c01843045d6be16bad85c0b857cad95b4b8d722fb5aabbd7f3075b6bc969ad45b8b7582ac5544b05612d2546ad952abe552ac959ac3540aad5c2cc560ac54fab4 ++
      wordBlock 11 60 0x628c558cb1a62ec619232564cc9d99333622cb5a334468ed15a0330676cf19732f624cc5a131b638d0d8833d650ce19f31f640ce991af55d8bf5832e2612c2973af15cabcd7a2fa5d2c397830b5d4b7d77303 ++
      wordBlock 11 60 0x6f6dc5aab726c0dcdbc3626c6d85b2380702d35a936d6cce15a83516bcd7dbab546d2d59abb4a6fed2da63586b2dbdb3b8269cd3dadb5c61ecd19532b642c898eb1e66acd994b37658ce59fb41690d258b313 ++
      wordBlock 11 60 0x718e35c7b8e73ce7dd4ba674eea1d53ab758eb5dcbba77ae95dc3c0776e71cd39d736eb9de399740ef9d0ba2720e49c3b8872ae59c5b986f8dd1b2b6c6b4db9a9b5d6d0df5b53796f4dc1bf36b708e0dbbb76 ++
      wordBlock 11 60 0x7f4f21e13c37dcfbdecbca796f31e6bce79ef41e8bdb7bcf7df03e17d6fb1f93f37b0fede93f47a6fb5eb3d77b8f11f13c67baf8de3bc97cce45d8ba3748ed5db3b772ee51c9bb3764ec1d7b86768e29c4bbf ++
      wordBlock 11 60 0xa01441c0160040540f80a00e0240b80c00a02c068210000640081a036044020240460480980f0440400301403a0700f0080060941300e030081fabf6782fe1f2be47cefa5f43ea7b4fc5f83c57eef51eabf9 ++
      wordBlock 11 60 0xfc2382f05f0f81f4438880c61904502906013c160530620b4290320660d01784d06a0ec2302808e15c2c04305c1241f83e0801301c84408a1502a84e0740f02b04807a128258590b409c1582a06c0dc20842 ++
      wordBlock 11 60 0x13e2805e0a115a2444909c13a2906089412a28c528b31602f86105d0e41ec370820f01bc3f88010219c3d0710ea1e44485c0ca198380760ee1ac398610c01884608310822c3486a0e81a04288611a1b03685b ++
      wordBlock 11 60 0x19e354798f11da3b0680d11b8374630c71dc348698df1c03d46d0c31c23c06b0d71c438c790ae1542bc5e89014424c548ab17e300530a71622c8540ac13c2dc5a0b516c2e45d0bb17023c4b0971302644d09b ++
      wordBlock 11 60 0x2184248510b2284548b1172304648212524c4347c11a20446c8711c1f83f4809002064888912721e4a08991d1f43ec918ca1d0378720f61b2394730cb1d23bc620cc1a8360758db1ce314750c81923d0670cd ++
      wordBlock 11 60 0x2bc4e4a11342b44c8a892b26a4d89b93827c4fca194428a518a3948292528a9153258550a595525c4bc99940282560a79562604c49d14c276540ac9102224788f8f92404849492a2483dc7f0ff20a41883908 ++
      wordBlock 11 9 0x12d2ae534a715b2b85749e13d).toArray

theorem row1058_length : List.length beta1betaModes.m3216.bad = 1329 := by decide +kernel

theorem row1058_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 0 100 = true := by decide +kernel

theorem row1058_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 100 100 = true := by decide +kernel

theorem row1058_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 200 87 = true := by decide +kernel

theorem row1058_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 287 70 = true := by decide +kernel

theorem row1058_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 357 59 = true := by decide +kernel

theorem row1058_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 416 53 = true := by decide +kernel

theorem row1058_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 469 48 = true := by decide +kernel

theorem row1058_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 517 44 = true := by decide +kernel

theorem row1058_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 561 41 = true := by decide +kernel

theorem row1058_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 602 39 = true := by decide +kernel

theorem row1058_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 641 36 = true := by decide +kernel

theorem row1058_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 677 35 = true := by decide +kernel

theorem row1058_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 712 33 = true := by decide +kernel

theorem row1058_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 745 32 = true := by decide +kernel

theorem row1058_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 777 30 = true := by decide +kernel

theorem row1058_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 807 29 = true := by decide +kernel

theorem row1058_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 836 28 = true := by decide +kernel

theorem row1058_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 864 28 = true := by decide +kernel

theorem row1058_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 892 27 = true := by decide +kernel

theorem row1058_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 919 26 = true := by decide +kernel

theorem row1058_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 945 25 = true := by decide +kernel

theorem row1058_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 970 25 = true := by decide +kernel

theorem row1058_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 995 24 = true := by decide +kernel

theorem row1058_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 1019 23 = true := by decide +kernel

theorem row1058_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 1042 23 = true := by decide +kernel

theorem row1058_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 1065 22 = true := by decide +kernel

theorem row1058_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 1087 22 = true := by decide +kernel

theorem row1058_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 1109 22 = true := by decide +kernel

theorem row1058_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 1131 21 = true := by decide +kernel

theorem row1058_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 1152 21 = true := by decide +kernel

theorem row1058_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 1173 20 = true := by decide +kernel

theorem row1058_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 1193 20 = true := by decide +kernel

theorem row1058_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 1213 20 = true := by decide +kernel

theorem row1058_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 1233 19 = true := by decide +kernel

theorem row1058_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 1252 19 = true := by decide +kernel

theorem row1058_window35 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 1271 19 = true := by decide +kernel

theorem row1058_window36 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 1290 19 = true := by decide +kernel

theorem row1058_window37 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 1309 18 = true := by decide +kernel

theorem row1058_window38 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3216).kinds (stencil GateBits.models[3]! 1058).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad row1058_addresses 1327 2 = true := by decide +kernel

theorem row1058 : Transfer.Receipt (stencil GateBits.models[3]! 3216) (stencil GateBits.models[3]! 1058)
    beta1betaModes.m3216.bad beta1betaModes.m1058.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row1058_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row1058_window0 row1058_window1) row1058_window2) row1058_window3) row1058_window4) row1058_window5) row1058_window6) row1058_window7) row1058_window8) row1058_window9) row1058_window10) row1058_window11) row1058_window12) row1058_window13) row1058_window14) row1058_window15) row1058_window16) row1058_window17) row1058_window18) row1058_window19) row1058_window20) row1058_window21) row1058_window22) row1058_window23) row1058_window24) row1058_window25) row1058_window26) row1058_window27) row1058_window28) row1058_window29) row1058_window30) row1058_window31) row1058_window32) row1058_window33) row1058_window34) row1058_window35) row1058_window36) row1058_window37) row1058_window38)
  rw [row1058_length]
  exact h

end Seven.GateSheet.beta1betaTransfers47
