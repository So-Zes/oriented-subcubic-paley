module

public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers82

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2982_addresses : Array Nat := (wordBlock 11 60 0x6ce274bbb4509c3e9a244e118444bd16b1da4bdc687771c1946c3e50264699c0d7232219f209b0800fdf3bbd7cc1885532e0c818c583422202cc4687a104c887c8b2162415908e20f2df4a8b642823403c0e1 ++
      wordBlock 11 60 0x3e07a1d0a08642459cc201bb0c449439842379978b516ce8a248b429827991c0f13f0384735b11e1988e91c236df83893023c3d47637206efbdf80901d6fa072bd6194105b89791dcd0c8309c68c090bc04f ++
      wordBlock 11 60 0x7421a5d48437b4e80340550a8d31a692c0544a9e612b2b4d1cbfb1f2d4285e002d126561bf900084e08abb810422e1ec8b7070405c041e0e443c298520cef8c55851058f04438340a0510ad82b2f65c8bf020 ++
      wordBlock 11 60 0xb50a5c1bbe15ce54441396cad68a581602a050ae14f22c45c81c228663708c370754eac8241120501c96b667745d6083b92e9020973cd878ee2030562e6115e10448763806d8d904e09812c4b29d128a6ba8 ++
      wordBlock 11 60 0x2e0089ceb4883e1d5fd8392c2c81c93a60d6068c1bf386c25c04b9374e1b00c98415f072268d521611814bff17e0a05f3fe83b1306b10c89e455f48c584e3f1eb90a7791205214a0b6eee238a529206215017 ++
      wordBlock 11 60 0x6d2fe05436f6dcdb5b640584ac481a8cc1fa3f8a1b6b05e3ccaa3f487025405b5081a4d8083f586e258051142aa3a1a940c26a03da8c0b268039c8ba50da06c3b0e924e08c9339c14cec2120482e2ebe11847 ++
      wordBlock 11 60 0x63cd78b48087085b5ae9766c6d89c296c6c2559b0404860c68170c91f0501afc3e2510f49b9291ee3c878b2d6ea58801374302de9bc9806f0fb86d0f46eeff2143140743347f93a7dadd9fc8a764ada8af800 ++
      wordBlock 11 60 0xf631cb39507a8f4de437c78e4f40295278cf15ac185066e59e5bfd62e0f4448c62ca54de5357792f7daa10d6f6f789c0037baf71cf3e27f4c541e03b106338b1b5321cf85f04130bb0483705c0640d81887c ++
      wordBlock 11 60 0x6384c4a392079c2a5e1b4b766484b73b2224ec5cc8c170eeddf8c35094264af00d7b644c6038676cfca1a0491305740639a8564eddabb40be178183d26b2f449f8077d6519e83ea28af3c753987ab0018c83e ++
      wordBlock 11 60 0x67ccf59e3491a2cc59b98266ce7e1631610a3bc9e16466aefc678041becd1a50d2666cc8610c37582684008475ac999638c2b21fd95b9b84cc4c408fb284581953d819600473b291ccca1c5b270fc3c08fc3f ++
      wordBlock 11 60 0x75cc6c4a16f176135b9c186ace3dd1c170e041cbe81d0c2da20b3ec82a2e469c1415b005aab90749068379082f807056060804e5cb44190faceda0b407290bd8c08b1143d89f1667121319fbc4188019c404b ++
      wordBlock 11 60 0xacaa4d14d189bcba669adca829269aa250b21620db1d0d4351a73f7815114510e426604892b3a7151102b9480e8d3dfb40988628c71932022492018c885d10a208738810b6233301782f484b246b8488918ba ++
      wordBlock 11 60 0x9ca6814b23193736d312e85cf36937cdd4128ca872709b95b93db0790cc18e04ceada72d62ac4ad86feb7a6a4d340a9953f40292925d3e398ace5c2b2a7a7ccf95404072b5024783b676977c6c53b282b82c6 ++
      wordBlock 11 60 0x8c28e6c4a7495c6b9095258d094128ae49426a2ba22a34f5cd0f1a34e29c8c92868c0ae643c5f5713c4facf03e8ad95aab49be82963ab751ea166c9e5ab156519a848f268943cc38d28a152aa48daa7a721a1 ++
      wordBlock 11 60 0x59a6a4fb9f6328b32c5aadb14b2d76c908d4aad7aaf4a2f52ccfd4c33cb791da3a4788f4dd9dc3a4a8d562aaa9352915a3446e8d92656b4f88d50da11ac896ce119335e705084f29e6be907c624712e6c4273 ++
      wordBlock 11 60 0x594b0d48a8c5a686145a8e5a48854d2e2608c1581b023da7a50124846089e714e35dcb8d80ae555cabd58ab04d098d2f5765395d6323008c6bfe86d57389558e1afd5f8bed7353c39abf96cd3a370b3a809aa ++
      wordBlock 11 60 0x9af2c0c5a454887657b497994c20caaf79c354ea94efaa26f97c578aa153d755389254b6aad843e28b9371b1aef24696554b0a7c116a6d360bae9cc7b31290d27a4243a85d46b105d8c456da165aa8556a2c2 ++
      wordBlock 11 60 0x4334de384aaa354662822252eb7cc34a9a766d52c282950a053f45a94f5c584b0a400a9e65d31574659544ea9d33a1644d69dd5364ecc59db514ef2675e06b2a74ecb067b15349c9893aea31dd4ccbc4d5ac9 ++
      wordBlock 11 60 0x520b5cc6cf83fb2fe9b1b74ad3dcfe4be97b2ca6425f9632dcd69d09072da92456448a216b18c96b4ccdb25c4ed2d264a6096731aa39df4c963232a7557731ea41e04cabca7d4a694a9f62dcab45ebe67dd42 ++
      wordBlock 11 60 0x4a95fabece69a13f29357c3ac8214f9a5af739ea257a4a4986bca4eacd33e7ed27afe75503aa0348936b3d0431c91923d0f512c3185ccd9ea720cc4f93a3348dd4cc9ec71ccbd039792ee60c849814022ca26 ++
      wordBlock 11 60 0x9052b291c53446a6d6798a3f12064047f8fd588f325a9287ae3ec714aaa86b0d72ad2a2a3bca294746e28a1f530b80c39ff8ec8b2b04754191623a473ad478d2ca0b3fd15e39283a86af15ea539314b91f199 ++
      wordBlock 11 60 0x39d1529023fabe9fe9a25d9355753b99b481266ae27833522647c9ea191750d2945b4642ad1ca91d2364655b39322eb41e14af22a4b5863de9ae7a4663f2c364ad873dc9b15fcba5a0afa57c933d51f0d9280 ++
      wordBlock 11 60 0xa146f294d09b00836b19e7582b029858e3f667697d8d3f46727f52a3a8816af46738a9067fd2b3a681a3d2a95e7382c14d55a31be374a4a3f149102995c2622c0aa2a3d3628e9b43c9470ec52239f156909d7 ++
      wordBlock 11 45 0x46b93f44e2f21c52ab74c8d12b209e66a51136678a8858f4f545a8ad1461f2210a30e41c69a42cc2a1117109a925b063e83cd1a0c6e4f41bda51414e350b).toArray

theorem row2982_length : List.length alpha1betaModes.m1087.bad = 1425 := by decide +kernel

theorem row2982_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 0 100 = true := by decide +kernel

theorem row2982_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 100 100 = true := by decide +kernel

theorem row2982_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 200 87 = true := by decide +kernel

theorem row2982_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 287 70 = true := by decide +kernel

theorem row2982_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 357 59 = true := by decide +kernel

theorem row2982_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 416 53 = true := by decide +kernel

theorem row2982_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 469 48 = true := by decide +kernel

theorem row2982_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 517 44 = true := by decide +kernel

theorem row2982_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 561 41 = true := by decide +kernel

theorem row2982_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 602 39 = true := by decide +kernel

theorem row2982_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 641 36 = true := by decide +kernel

theorem row2982_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 677 35 = true := by decide +kernel

theorem row2982_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 712 33 = true := by decide +kernel

theorem row2982_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 745 32 = true := by decide +kernel

theorem row2982_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 777 30 = true := by decide +kernel

theorem row2982_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 807 29 = true := by decide +kernel

theorem row2982_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 836 28 = true := by decide +kernel

theorem row2982_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 864 28 = true := by decide +kernel

theorem row2982_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 892 27 = true := by decide +kernel

theorem row2982_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 919 26 = true := by decide +kernel

theorem row2982_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 945 25 = true := by decide +kernel

theorem row2982_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 970 25 = true := by decide +kernel

theorem row2982_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 995 24 = true := by decide +kernel

theorem row2982_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1019 23 = true := by decide +kernel

theorem row2982_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1042 23 = true := by decide +kernel

theorem row2982_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1065 22 = true := by decide +kernel

theorem row2982_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1087 22 = true := by decide +kernel

theorem row2982_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1109 22 = true := by decide +kernel

theorem row2982_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1131 21 = true := by decide +kernel

theorem row2982_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1152 21 = true := by decide +kernel

theorem row2982_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1173 20 = true := by decide +kernel

theorem row2982_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1193 20 = true := by decide +kernel

theorem row2982_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1213 20 = true := by decide +kernel

theorem row2982_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1233 19 = true := by decide +kernel

theorem row2982_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1252 19 = true := by decide +kernel

theorem row2982_window35 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1271 19 = true := by decide +kernel

theorem row2982_window36 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1290 19 = true := by decide +kernel

theorem row2982_window37 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1309 18 = true := by decide +kernel

theorem row2982_window38 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1327 18 = true := by decide +kernel

theorem row2982_window39 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1345 18 = true := by decide +kernel

theorem row2982_window40 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1363 18 = true := by decide +kernel

theorem row2982_window41 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1381 17 = true := by decide +kernel

theorem row2982_window42 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1398 17 = true := by decide +kernel

theorem row2982_window43 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1087).kinds (stencil GateBits.models[3]! 2982).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad row2982_addresses 1415 10 = true := by decide +kernel

theorem row2982 : Transfer.Receipt (stencil GateBits.models[1]! 1087) (stencil GateBits.models[3]! 2982)
    alpha1betaModes.m1087.bad beta1betaModes.m2982.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩,row2982_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row2982_window0 row2982_window1) row2982_window2) row2982_window3) row2982_window4) row2982_window5) row2982_window6) row2982_window7) row2982_window8) row2982_window9) row2982_window10) row2982_window11) row2982_window12) row2982_window13) row2982_window14) row2982_window15) row2982_window16) row2982_window17) row2982_window18) row2982_window19) row2982_window20) row2982_window21) row2982_window22) row2982_window23) row2982_window24) row2982_window25) row2982_window26) row2982_window27) row2982_window28) row2982_window29) row2982_window30) row2982_window31) row2982_window32) row2982_window33) row2982_window34) row2982_window35) row2982_window36) row2982_window37) row2982_window38) row2982_window39) row2982_window40) row2982_window41) row2982_window42) row2982_window43)
  rw [row2982_length]
  exact h

def row2988_addresses : Array Nat := (wordBlock 8 60 0x65104c585f0550576c0b040323026d555e224b201f1e21561501144f5c6317161164545d130a09085362691d076b4e6a5a066871596770125b66006f ++
      wordBlock 8 60 0x47408780869541779124373a858b763c3938848a2c757f34334936357e8932908f838e942b272a293b287473721b1a191c606e184d610d0c0f0e5251 ++
      wordBlock 8 33 0x887d8c987c26434a4645448d97317b968292427a7981937830252f2e482d3f3e3d).toArray

theorem row2988_length : List.length alpha1betaModes.m1061.bad = 153 := by decide +kernel

theorem row2988_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1061).kinds (stencil GateBits.models[3]! 2988).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1061.bad beta1betaModes.m2988.bad row2988_addresses 0 100 = true := by decide +kernel

theorem row2988_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1061).kinds (stencil GateBits.models[3]! 2988).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1061.bad beta1betaModes.m2988.bad row2988_addresses 100 53 = true := by decide +kernel

theorem row2988 : Transfer.Receipt (stencil GateBits.models[1]! 1061) (stencil GateBits.models[3]! 2988)
    alpha1betaModes.m1061.bad beta1betaModes.m2988.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩,row2988_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row2988_window0 row2988_window1)
  rw [row2988_length]
  exact h

end Seven.GateSheet.beta1betaTransfers82
