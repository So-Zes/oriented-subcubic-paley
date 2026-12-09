module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers65

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2929_addresses : Array Nat := (wordBlock 11 60 0xd40803101769ed389900901020dd104f0081599eb3c18ed8dfab2864efc5f83657ec334a2b25648fb9f6bec640c7dafb5e7de330a031a632c61ae3ae6b0460b58b031e2ac9b3a974306a091536eadb44710c ++
      wordBlock 11 60 0x6a2d405280a05601a09957190ee5de4710603c63833a6731b235b3766ced1d9c6a05e3ba34b31660cbe34467656ca9db80019cc718dc2575e4b0958dc1aee05e53e508434c2083e132269f1c7e080465fd3f9 ++
      wordBlock 11 60 0x2cc639c798c312e30c395f7465722c1582a4dd9bcc4b8e6db9e0150004db0a7b6b29c535b494c292d98a3143642d809f4232c43742389e13e10de58261a90bc1cc470c21802ec458ca17c58c7a8f2594b2016 ++
      wordBlock 11 60 0x8a10322b0570f4d25a444f89d01201c4d0aa1ce26344686d019fb3e81000c7c36f06200599b32848d65c5986714f51ff46206c368c28296fe6121f8a2710608243cc30047e1c9162f70b0bb1717bc078b4466 ++
      wordBlock 11 60 0x8eedf20808000afa20c07e81a1ee028720eed144b0926e02344642a1170a04488a10eeb5c10492f25e035c2d0cce64748e80c717a2e8e5220445cbc011ce5a41d019028d4da918b0160b028455698d2e05451 ++
      wordBlock 11 60 0x202f187f9007883f87ebf81f2eec790f67643b07532c216425ab8db142e0c4e3c98fe2621b0c57370de30c7d0d031069022868306158c37c4450b93dd1785a9c981b1702b855443151100518a68f020a0ec19 ++
      wordBlock 11 60 0x668cb594bf47e63419332263b09dd8b5a252e01e9bfd87d2002305a24e0a1e9128790f1c9312473c6049043a04845c34c2e22b008893921722bc9cbd82664d5ea93025cea1f5bac741080838078b4e7c82411 ++
      wordBlock 11 60 0x864308b9be003e5b05a0ac0190860f08483905c4087f6e4da9dd3be1e8245db0ef11eee04412d1c0e10250a079c09c6b0232f41b2188210c80741d81a0300b428b4d8a914c2c34a68cd04650326771be37338 ++
      wordBlock 11 60 0xecd083a8978ea25449b741291b4480546b6e246cb8530613090c3d04a46836c330ce5dcb6b9472259cc800d74cdf5bd1592acf1605c0f0f901c3a154812de1b995129458c7084b088275e7c3c87026e1a870 ++
      wordBlock 11 60 0x28ed88a090d6ba429c30710dce6a254600ca3005fc4917c399aa8bd7305b9ca8bb8f62dc5a8b615ae3a2246490216c548e2025104080a414f08a2e05310d07e2c88583614a0a04e81d15c2c87d0f30183c347 ++
      wordBlock 11 60 0x54415f490682c40c810357871d81a0fc77f1d07dbbd8e40cc798f576a3b59a8eb65c3c1f910e84c3786c12a70ef4422bd024a46c37be17b844dcb01c1742c89b80e756e9c84415784f047d0f76c843e14b68 ++
      wordBlock 11 60 0x7ce569bdc522aaddc648c66e2345b3bf719e520a5944646509b0b1e27eec0269227f70ec9191e2390c01ebdb8f80f09e44827af682f13a88c2cdaa13b7b2ffe214820701709a015270f580893125eea8173a4 ++
      wordBlock 11 60 0x3e27bcf650e93a7b97b555b4b5066b59599148ec08df79af99cebfc1aa5f8bf83f2fad58be39c7c8474ba3df8be5d4b816f1c8645c83d780118c1b8e331a04cc538d01e620b045b2c2e94af15d6fcfa86595b ++
      wordBlock 11 60 0x91d5e2bb575ae322d2b27f914748e81ab34e8badaa263ec7ca7b9be36955ad11e6a8535ce619f9cb3a2439d35a321a71ce29bf214e8ace908672dea6b4d499eddca24d2adab61c738c70eb54a038a8967b510 ++
      wordBlock 11 60 0x526a50e6a91a2f2b146cabb1d4aa94529b1549a54caab13622c3d863b092a90cf0afc76545d27af6a1944d724fca0a5c9d4540a7108a973c277ced9f79f0bf2b0af3aa69dad1a714dd64e64a4daf523d2c285 ++
      wordBlock 11 60 0x3314d24a9a04074ca4a52e926678ff52ca5724a9157f4b6956821e457aacedcaad55e89ed9aa95567e15424754b2c6a92a295f436d749b3d49cd64af1b5ab2ad52c6b42b228f9923ceb06cfa95a8ea5a9fd9d ++
      wordBlock 11 60 0x626665744b399d4626959cb3766a624c598530e8b515348726cc59498d4e4d2ae6b3268571ae09e2b7ac5adf9deb76c02dca34b6273ad25ad379662cb94aa617550357cad132cf54c0970dad543609d2d21ac ++
      wordBlock 11 60 0xa7483267a0da7082905cc7a6a81103d2f3fa8068924c43f2a12ba1c4332e10aa105d741d86b0fa02c2d5ab09560c1a7fd1cad327ce09f5446c127f3059e73c981b019806517ed62378bd0db2f2a416ad779ad ++
      wordBlock 11 60 0x9c938567b104648b6db2634493067a221aca9112355f4809097acbeabb6c64e1b347c9f15255e47f56d1dd5147b2c0c9a754749b51acb69b936a6dd48a9734ea059e41c94e5a4b5a7d4f69e53b32c94a6acd4 ++
      wordBlock 11 60 0x5872f56125499964a4ba5152164248a8f49e942c65824975f24825a510a12b9a83974a0653a9f542a794eca45346a0ee1fa3e73ed2e9b7ab46c53c5a94e54dd02d33a627fe96d7d50f5e6bbd7450139a752d4 ++
      wordBlock 11 60 0xa86654d353692c68903209a6080a89a00b072ed0f21d43686aa848933a862a748342f2dd09cad579415362c0576aea59500b75284ef26255cc21595b43baaa9561fb5fd590deaf74fa9e6e049a4e0b15625bf ++
      wordBlock 11 60 0xa1969a85af035e66d74cd1b2d335739a3a4961276cec5b2b5d7754c5d9418f2abf56f2f0e42314616dd1622b3852feb35b293c70122a5f54e926b025e48290cdc27aae1264d72384735bd1bd1e46c668cbd49 ++
      wordBlock 11 60 0xac67c17daf93747ad8bd0a9307a58b5096292b98ad449a073ce5cca394b95725145c4b84ed4ee91a75d6dceb918b696ace991075969ce059b299685195db6f988a68b78ae13326160f3f4fa4fc604be0dcd57 ++
      wordBlock 11 60 0x9baa6d4c9e23c08cd14d68ace88a7cd114907b687afaab86caac23c4ef69d37d4aa8a83e6c597996821272204b353ea6a1642968109508a3b5ba519aa3c68d187312a046a58630a45f6e1322283f8c017fd1b ++
      wordBlock 11 33 0x2b9adaac4e256b4547e67d1bf376a9ad8559b5ea8ed627bb50b1cf45469b273949591b1ea3ac6d25b0aa31451d5).toArray

theorem row2929_length : List.length alpha1betaModes.m1090.bad = 1473 := by decide +kernel

theorem row2929_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 0 100 = true := by decide +kernel

theorem row2929_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 100 100 = true := by decide +kernel

theorem row2929_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 200 87 = true := by decide +kernel

theorem row2929_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 287 70 = true := by decide +kernel

theorem row2929_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 357 59 = true := by decide +kernel

theorem row2929_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 416 53 = true := by decide +kernel

theorem row2929_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 469 48 = true := by decide +kernel

theorem row2929_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 517 44 = true := by decide +kernel

theorem row2929_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 561 41 = true := by decide +kernel

theorem row2929_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 602 39 = true := by decide +kernel

theorem row2929_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 641 36 = true := by decide +kernel

theorem row2929_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 677 35 = true := by decide +kernel

theorem row2929_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 712 33 = true := by decide +kernel

theorem row2929_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 745 32 = true := by decide +kernel

theorem row2929_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 777 30 = true := by decide +kernel

theorem row2929_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 807 29 = true := by decide +kernel

theorem row2929_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 836 28 = true := by decide +kernel

theorem row2929_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 864 28 = true := by decide +kernel

theorem row2929_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 892 27 = true := by decide +kernel

theorem row2929_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 919 26 = true := by decide +kernel

theorem row2929_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 945 25 = true := by decide +kernel

theorem row2929_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 970 25 = true := by decide +kernel

theorem row2929_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 995 24 = true := by decide +kernel

theorem row2929_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1019 23 = true := by decide +kernel

theorem row2929_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1042 23 = true := by decide +kernel

theorem row2929_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1065 22 = true := by decide +kernel

theorem row2929_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1087 22 = true := by decide +kernel

theorem row2929_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1109 22 = true := by decide +kernel

theorem row2929_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1131 21 = true := by decide +kernel

theorem row2929_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1152 21 = true := by decide +kernel

theorem row2929_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1173 20 = true := by decide +kernel

theorem row2929_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1193 20 = true := by decide +kernel

theorem row2929_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1213 20 = true := by decide +kernel

theorem row2929_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1233 19 = true := by decide +kernel

theorem row2929_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1252 19 = true := by decide +kernel

theorem row2929_window35 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1271 19 = true := by decide +kernel

theorem row2929_window36 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1290 19 = true := by decide +kernel

theorem row2929_window37 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1309 18 = true := by decide +kernel

theorem row2929_window38 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1327 18 = true := by decide +kernel

theorem row2929_window39 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1345 18 = true := by decide +kernel

theorem row2929_window40 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1363 18 = true := by decide +kernel

theorem row2929_window41 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1381 17 = true := by decide +kernel

theorem row2929_window42 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1398 17 = true := by decide +kernel

theorem row2929_window43 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1415 17 = true := by decide +kernel

theorem row2929_window44 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1432 17 = true := by decide +kernel

theorem row2929_window45 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1449 17 = true := by decide +kernel

theorem row2929_window46 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩ (stencil GateBits.models[1]! 1090).kinds (stencil GateBits.models[3]! 2929).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad row2929_addresses 1466 7 = true := by decide +kernel

theorem row2929 : Transfer.Receipt (stencil GateBits.models[1]! 1090) (stencil GateBits.models[3]! 2929)
    alpha1betaModes.m1090.bad beta1betaModes.m2929.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5,6],[1,4,2,3,0,5,6]⟩,row2929_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row2929_window0 row2929_window1) row2929_window2) row2929_window3) row2929_window4) row2929_window5) row2929_window6) row2929_window7) row2929_window8) row2929_window9) row2929_window10) row2929_window11) row2929_window12) row2929_window13) row2929_window14) row2929_window15) row2929_window16) row2929_window17) row2929_window18) row2929_window19) row2929_window20) row2929_window21) row2929_window22) row2929_window23) row2929_window24) row2929_window25) row2929_window26) row2929_window27) row2929_window28) row2929_window29) row2929_window30) row2929_window31) row2929_window32) row2929_window33) row2929_window34) row2929_window35) row2929_window36) row2929_window37) row2929_window38) row2929_window39) row2929_window40) row2929_window41) row2929_window42) row2929_window43) row2929_window44) row2929_window45) row2929_window46)
  rw [row2929_length]
  exact h

end Seven.GateSheet.beta1betaTransfers65
