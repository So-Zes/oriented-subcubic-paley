module

public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers76

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2958_addresses : Array Nat := (wordBlock 11 60 0x20e5380f83113cdfdbf3f01a45c4bc8e907a0c03a87d120231c2bd484cd784211f264629cc9652304548e11b772ef85109d1382bc568aa14ae61cdbdc7c23a07b92b1582902f0bb34c664a393b1aa6146315d ++
      wordBlock 11 60 0x75ce3008b8b7526340805f8566a4d29a4344684cf9aa33a660cb994324644cf18930860cc11812fe62c3042c0fc134298510a0216154327defc8bb1742e45b0b51692f41cc899011f8435d5c00876da82c0a6 ++
      wordBlock 11 60 0x2da415c819580b035c7b8d25449c929232444d89813525e081b3b661c2388a042e2701fc4888d10c2c83106f7f0da42a8de85a38dfd3650ac382198f1748e89ff8a37f82c20236c0b42ae00c3c14e4103086c ++
      wordBlock 11 60 0x2245521fb71222549de86b706df01182d7102e85c0b61823005f8be044085db0d41a23406e8dc1b4364628c418433c670cd196ed41b8571ea0d824844794fb60c35707c1e46517b12c2504d8980c61c1cf3a6 ++
      wordBlock 11 60 0x29a530a5946288544a794127e4f89d139286508729642c6584ae15b2d059e038fa76e68cd00380941141fc23251089b091d24d084923d384e20c98be3036e49f20b5034dd1b99552ac0901915777017620b72 ++
      wordBlock 11 60 0x1a0240b012018020128651d8f20bbbc72eaf39ac87b2d6f2e0c83c2f8de1bb9ad358398793ea8102e45b9001f64308339603ae5df295a0390240f3c16f21d0d73c36ec1d8d5c0e058f7ded18e1ce3da030e4 ++
      wordBlock 11 60 0x6b80e43c0c7234598bc006704e71e33e9829079ad8480f830c8b9622e600a05c10722ebdda3d97fb0e1b705c1342c47f14a32c061c73ad766f89fdc366da16c4c8ae220514c981484a4b80b81300a00402000 ++
      wordBlock 11 60 0x70cf5a14b5f1104809a18c8630d5c4b9d7a0fc5fa4246c4150408d323c4a4c400e70ee85ebbf37ef081b004f11636c90937300029e797075900a1f36b0b22a08495000e00dddbc07fc285bdb9a792fae0b41f ++
      wordBlock 11 60 0x7c0f6c780f977869c76bb1334f08d78ee7a2619d43f61ae2243487185f0d1d2ba32063fc87c0387a2a4850260661a0373b074eeaa060bc0ccfd46b0677f237e0b8c801e02de63ee836d602007a1985f80c815 ++
      wordBlock 11 60 0x5ee50750f87140a62015386e52014430279070af3d27b00ec2604708425c4a95978a09c173a025af11bd0bd2b0e7c960356c8361ae8c907412c233cd834104bebe87ce1a8390ef1e8fb1d919b216f9a0540f ++
      wordBlock 11 60 0x22c19036bde141109ee89f0eedd4d4370338d8cc38b309c148758f37025be091021fa4388441582664208b802dc451b79496d04f4c7b5a2c1074af84310424c47bd585022899b9372a0ac1a3ba77ee11be82a ++
      wordBlock 11 60 0x9891e907332982832604e540a82e4751753876e46a9e54f12ce91c18954cd76d154d29953a26d4d733da9af05d4be97c351694d19ab4cb99549695a294753f27faa6568c3d8143a8722004908e10e2d221919 ++
      wordBlock 11 60 0x43ea828fc6850ab068ea83a36a2e4bd22444a22599fa965358fc9dd8b48aa2c9d439d352789f64391498544d5f9356799f743b1822c1d339a718e11ba3666c24acd7a3d19d10284588c9d5f2b95951325fa0a ++
      wordBlock 11 60 0x968b99722de5bab69742e749c7b522ad55a8b4167ace5aeb591622b4f6bd97aaee5d8ba5372f95ef1d2361d539e71ce19bb3686c65250da5f208f9255530b8d26a604b717230aaf9274610f29f8b6a8647d19 ++
      wordBlock 11 60 0x51d14e271d63a2720e29bd36a6ca874833e694e859f0a147be535113d8a699dcc39c540e3da0741e92999b2c67f1be6fa279c348d131e73a07123746d5fa8dd16cd24ac93d30a5c378b0a644cd45c8ecf24b6 ++
      wordBlock 11 60 0x4ea9cda4a6c4d46d9582a4a26b0d5eab8592cd25049e9fb3e8ef2a5566b7d5ba895a2a899432664ac918fb1c654c698cb1862ec4d8931b546d51a92ef6a0d3da43456ab1d51b4704512ee80a0451b2e281203 ++
      wordBlock 11 60 0x3e896128a624bb18a2ed218d2a1d63ac0578b319f4c58f88419cb3168472585b00a6a9519e33565cd02744eaa5349d871d860290920a3e496925222435fe84996b20628bf93c2774ec9fd3f27a4f29a133a64 ++
      wordBlock 11 60 0x9ce91ceca339c0894f1b1d9106dd194f54fb3b938d054708c67c4ed3973dd2ca524c697a89516564ab67b51459141cf34fe9f6ab95b4a95c52f569aab3ca8fd564b13f0772761ca95abd23b4718a913e88484 ++
      wordBlock 11 60 0x42690148ad86747a64fca298539a845248f081906a4852ab65981e8974aa15aa90528a3d49c6b65719590b048bcc562334b4728d24dcd393b365863039126e12d49c67acd997b419a334264cce46a8f66d9da ++
      wordBlock 11 60 0x5532c2561bf58aafd5d2cba694c99c52ca554a0f0310610b6d8348c53a75e559be934c8a4931660a77e4534d8ab14223b4c9546e533272972a494b4bc98d38e8247d4108452633794328e5f4e4a0d49a3f209 ++
      wordBlock 11 60 0x3ea95d4cae55e2bad0da1792921e544c79d3432974803e2869282975c0d10f5c8694f33275d09a5b1fcf72164bea6d6e3433d524588b098f291917c575008650aa184291453e4444df2bd86b0795d4da982b1 ++
      wordBlock 11 60 0x50cb1994b4e68e8c11e49996f3726f4f9a3919900a24504a315db233c52625acda9bb4028d4643fa88d40a8a59ac78f0cf0902b85554565f6800fe4735a47fcfdc485e51de3948b3991153849094b43e98c85 ++
      wordBlock 11 15 0x13d1011fe9e518e2fc495e73bce04969b148235221).toArray

theorem row2958_length : List.length alpha1betaModes.m1111.bad = 1335 := by decide +kernel

theorem row2958_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 0 100 = true := by decide +kernel

theorem row2958_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 100 100 = true := by decide +kernel

theorem row2958_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 200 87 = true := by decide +kernel

theorem row2958_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 287 70 = true := by decide +kernel

theorem row2958_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 357 59 = true := by decide +kernel

theorem row2958_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 416 53 = true := by decide +kernel

theorem row2958_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 469 48 = true := by decide +kernel

theorem row2958_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 517 44 = true := by decide +kernel

theorem row2958_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 561 41 = true := by decide +kernel

theorem row2958_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 602 39 = true := by decide +kernel

theorem row2958_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 641 36 = true := by decide +kernel

theorem row2958_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 677 35 = true := by decide +kernel

theorem row2958_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 712 33 = true := by decide +kernel

theorem row2958_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 745 32 = true := by decide +kernel

theorem row2958_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 777 30 = true := by decide +kernel

theorem row2958_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 807 29 = true := by decide +kernel

theorem row2958_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 836 28 = true := by decide +kernel

theorem row2958_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 864 28 = true := by decide +kernel

theorem row2958_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 892 27 = true := by decide +kernel

theorem row2958_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 919 26 = true := by decide +kernel

theorem row2958_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 945 25 = true := by decide +kernel

theorem row2958_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 970 25 = true := by decide +kernel

theorem row2958_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 995 24 = true := by decide +kernel

theorem row2958_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 1019 23 = true := by decide +kernel

theorem row2958_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 1042 23 = true := by decide +kernel

theorem row2958_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 1065 22 = true := by decide +kernel

theorem row2958_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 1087 22 = true := by decide +kernel

theorem row2958_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 1109 22 = true := by decide +kernel

theorem row2958_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 1131 21 = true := by decide +kernel

theorem row2958_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 1152 21 = true := by decide +kernel

theorem row2958_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 1173 20 = true := by decide +kernel

theorem row2958_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 1193 20 = true := by decide +kernel

theorem row2958_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 1213 20 = true := by decide +kernel

theorem row2958_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 1233 19 = true := by decide +kernel

theorem row2958_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 1252 19 = true := by decide +kernel

theorem row2958_window35 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 1271 19 = true := by decide +kernel

theorem row2958_window36 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 1290 19 = true := by decide +kernel

theorem row2958_window37 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 1309 18 = true := by decide +kernel

theorem row2958_window38 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1111).kinds (stencil GateBits.models[3]! 2958).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad row2958_addresses 1327 8 = true := by decide +kernel

theorem row2958 : Transfer.Receipt (stencil GateBits.models[1]! 1111) (stencil GateBits.models[3]! 2958)
    alpha1betaModes.m1111.bad beta1betaModes.m2958.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩,row2958_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row2958_window0 row2958_window1) row2958_window2) row2958_window3) row2958_window4) row2958_window5) row2958_window6) row2958_window7) row2958_window8) row2958_window9) row2958_window10) row2958_window11) row2958_window12) row2958_window13) row2958_window14) row2958_window15) row2958_window16) row2958_window17) row2958_window18) row2958_window19) row2958_window20) row2958_window21) row2958_window22) row2958_window23) row2958_window24) row2958_window25) row2958_window26) row2958_window27) row2958_window28) row2958_window29) row2958_window30) row2958_window31) row2958_window32) row2958_window33) row2958_window34) row2958_window35) row2958_window36) row2958_window37) row2958_window38)
  rw [row2958_length]
  exact h

end Seven.GateSheet.beta1betaTransfers76
