module

public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers16

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row370_addresses : Array Nat := (wordBlock 11 60 0x708ba5fdaec712ee1fe4be9bd42625b435dac759035872901653cc7a55165acbc772af5d7d3276c2f6256d12ab917e09b287470aa68c68608e919ab067d946a3a30766edf5d5b3b6ff2e643b3c7e6c3a1b3ae ++
      wordBlock 11 60 0xa9b4ddfbbb5784d59e640f9d9441e6bce5fecb5b5bde96345ab04637d2dee424908632464fbe26e8f8dbabf876ebc9c73c480530a7150d89ed5e08b6d83133a9ac19834fae3eb7c8fd2161949984ef95f3428 ++
      wordBlock 11 60 0xae1206b8d72ae7252825055c9522a4d627eced1a23be94955da2b466a6c91af3988172aa6552d8b8d9e373e88dede21849693b091b837184b48e933c080139606b699055debc2e3a07409a03b1a9527aa5d4c ++
      wordBlock 11 60 0x61947a8fd20624f2df934ea8515e62bc69cd31a2c2f85f31edf74b48f94f1eabd684308a9eb87a8d476a74dd77539203b637b7512a2adfadd5bd88bad9fd24e7fd00a0326a77d50a48ef2ad4096b8d958533a ++
      wordBlock 11 60 0x634c6e45b819ad2327a31759cc6167bc95acf29964f7664b669f3335b54fe5b4b7970fc5714bb9f8cfda634d6a4ddde9bd49eb0827eaf49ed2d573acb598ba1784165b105e172dca3950585d475c15d170d75 ++
      wordBlock 11 60 0x6a8da1bcc97a43489b94566ab012625295eedaa3d37a6e709a6853b7a4c019736c7bf2ca8bd618c9249b741f99f4d9752cd644d6d7e3296c4f6a57513abb18182b396fccf5c04ba910c422050768353e20d08 ++
      wordBlock 11 60 0x6275b26bc3c5cae1a6e43d87eb9a1f4515eb39e744e99d4bf595364738f720aad795f33677514a6157a30b0974f3e23bc787df201f84fb9153c580ba09e5195814f35fccadb33dd961456afc6287323e4ab4b ++
      wordBlock 11 60 0x7fd2fe6fd0a898bedecb087db46e3abac61efd1d841485b122513faa4b28e24b9e73f1b2165198db59da4b4aad0d4168b51724b4d6a393736dd96dcd3ad4ea2b6add9f2b7a7d3a97553626d4d97a35ae0ec1e ++
      wordBlock 11 60 0x5a129a60ce1a1949eacc4e8a4c7dc85288a7155c8c54a634ca99d34668e9aa04738e550e3cc988690d598ba1a7119e9cba2a74ed9e1bd07d53526aca07c8bcdc7bc580730e71d0e8a10723fb85594bb9c5bb9 ++
      wordBlock 11 60 0x8672f25ec29714ff58f2d2642d69cb40695132295c5a74b0ae6946966cce1d7c375dee31ddbff98138285c4d8711da4dc47684ece50d5277ae7635be76def8659d66690efe52d58894e2178b1c69ee35e0c01 ++
      wordBlock 11 60 0x5ecc8daeb977910296aca99933ae87d2cab716eb4c6a61acfabb48d91ce0a4e383ac6c0d97d648cccc2b2b4764ad7dccc0c95732e9745d8e0c99b039a81d2b26652f8bd0ea38c8379f04276d117f304a0dc86 ++
      wordBlock 11 60 0x2469a4c7a0825a224658f401a688eda1854a999339682d20a534293528a545f0bf4028090703a53c1851c8d558b0edd93f59b74198cc089130bdf04239e146221314886bad8ad518891198b445aa7552aad56 ++
      wordBlock 11 60 0x4368fd3d2a82f8278a21ea5027acf61ed3e22a13ba764f09e45a96b3fea685b2041865c502a9d4120c819a9f422234680fc02669cefa1c5527946ea123f03f888ac2586488959fa2007d0299134ae61443855 ++
      wordBlock 11 60 0x4749d02388f27a054f0a414f8aacb01614bc97ce91d324e4a0179d44628c919a700843d91f17b0ee80c458ce1f003cd29dd434a9c348a0512324778b91d04c4769334208f0550450c0230678fa272048d31de ++
      wordBlock 11 60 0x176170632735925e4ae09949e1e0539bb3084e1318b40fc310ea9980981b04d8d22065040d9aa3cc87922a805605fd2815622456514a534a89552b2144268550b26423459917a654d80b41712c2e48e136973 ++
      wordBlock 11 60 0x45897515a2d45c1184713c0287812027b5542880200515e2f05ea6e4de1042409127c058f12424faab1252714b21a0499a92fc34d3009514a2c94c2991849709d84b12e5000c1e44889fd5721f1b80e442056 ++
      wordBlock 11 60 0x6a96c9d04912c4fc0b9e34869f95684a1b436c4180b3122e82d0c54e4b202d9782b6260270df1c0140862270a2434880541cc8c0c60574d4490c88584d64949522a43a2680d22831c648c98e74008dc8b95d ++
      wordBlock 11 60 0x2aa594b723546c70438906292078d822148ea0cfd8ad15c09cfe2bc57aaf8fe91d23c70ce21cd080240c82580cc248d417d0ce1b40482b4b40444a01c5646b0f41e935a290788f23102c41529738c71c600c1 ++
      wordBlock 11 60 0x28679cc014f1e0390b11fe30e714b50d92a27bcc10523906b88204d0ec2846f10a2a6090da1f044a931442b43066dc5310b370ad4dc9ba542a81512a3166460e12c12327245b921394b11631d13b20dc1c147 ++
      wordBlock 11 60 0x2da5d074a0a3383a905975522220650f3018684ed217548438010032364709320c41a0fc8107421052c101b244692542ab60bc4d43e17039ea70978802ee454d20650ea424a682136689125a863a06f4d58d4 ++
      wordBlock 11 60 0x41e8ec760a91f204143a8a30ca58cc99a0fe7585595a3eca3946a8f5203ec6c19b3ee3f411a4d36a095131b649c43c9b1374c20a16026223e480161972527e47f86a1a21aca31571c438d461580f23954918a ++
      wordBlock 11 60 0x3e4945291f310a218b19642d86341823440c81c1a1c02841c08294803a6bd102465040000095e2be59ce59cc07a3d51e97a07c13c038313ea228660f701c68cee21954c3343186413e3b8040b83284c075932 ++
      wordBlock 11 60 0x2ec4503114c33a6f02f8430881b84e06f562274a70a31601643eac732a204eb8c733c208ec0c856e358a81ee30235c7080a06c6f957ab32a40895f99633e6802ea75158458dfab9570ae95d81928a5501328b ++
      wordBlock 11 21 0x3b0784043910729407cd8a22490a103993400c62c3d16f39ca6c3d92e).toArray

theorem row370_length : List.length (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) = 1401 := by decide +kernel

theorem row370_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 0 100 = true := by decide +kernel

theorem row370_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 100 100 = true := by decide +kernel

theorem row370_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 200 87 = true := by decide +kernel

theorem row370_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 287 70 = true := by decide +kernel

theorem row370_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 357 59 = true := by decide +kernel

theorem row370_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 416 53 = true := by decide +kernel

theorem row370_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 469 48 = true := by decide +kernel

theorem row370_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 517 44 = true := by decide +kernel

theorem row370_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 561 41 = true := by decide +kernel

theorem row370_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 602 39 = true := by decide +kernel

theorem row370_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 641 36 = true := by decide +kernel

theorem row370_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 677 35 = true := by decide +kernel

theorem row370_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 712 33 = true := by decide +kernel

theorem row370_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 745 32 = true := by decide +kernel

theorem row370_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 777 30 = true := by decide +kernel

theorem row370_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 807 29 = true := by decide +kernel

theorem row370_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 836 28 = true := by decide +kernel

theorem row370_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 864 28 = true := by decide +kernel

theorem row370_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 892 27 = true := by decide +kernel

theorem row370_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 919 26 = true := by decide +kernel

theorem row370_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 945 25 = true := by decide +kernel

theorem row370_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 970 25 = true := by decide +kernel

theorem row370_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 995 24 = true := by decide +kernel

theorem row370_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1019 23 = true := by decide +kernel

theorem row370_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1042 23 = true := by decide +kernel

theorem row370_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1065 22 = true := by decide +kernel

theorem row370_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1087 22 = true := by decide +kernel

theorem row370_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1109 22 = true := by decide +kernel

theorem row370_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1131 21 = true := by decide +kernel

theorem row370_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1152 21 = true := by decide +kernel

theorem row370_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1173 20 = true := by decide +kernel

theorem row370_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1193 20 = true := by decide +kernel

theorem row370_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1213 20 = true := by decide +kernel

theorem row370_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1233 19 = true := by decide +kernel

theorem row370_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1252 19 = true := by decide +kernel

theorem row370_window35 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1271 19 = true := by decide +kernel

theorem row370_window36 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1290 19 = true := by decide +kernel

theorem row370_window37 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1309 18 = true := by decide +kernel

theorem row370_window38 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1327 18 = true := by decide +kernel

theorem row370_window39 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1345 18 = true := by decide +kernel

theorem row370_window40 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1363 18 = true := by decide +kernel

theorem row370_window41 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1381 17 = true := by decide +kernel

theorem row370_window42 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩ (stencil GateBits.models[10]! 1067).kinds (stencil GateBits.models[3]! 370).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad row370_addresses 1398 3 = true := by decide +kernel

theorem row370 : Transfer.Receipt (stencil GateBits.models[10]! 1067) (stencil GateBits.models[3]! 370)
    (alpha1betaModes.m1067.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1067).kinds)) beta1betaModes.m370.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,1,3,6,5],[0,3,2,4,1,6,5]⟩,row370_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row370_window0 row370_window1) row370_window2) row370_window3) row370_window4) row370_window5) row370_window6) row370_window7) row370_window8) row370_window9) row370_window10) row370_window11) row370_window12) row370_window13) row370_window14) row370_window15) row370_window16) row370_window17) row370_window18) row370_window19) row370_window20) row370_window21) row370_window22) row370_window23) row370_window24) row370_window25) row370_window26) row370_window27) row370_window28) row370_window29) row370_window30) row370_window31) row370_window32) row370_window33) row370_window34) row370_window35) row370_window36) row370_window37) row370_window38) row370_window39) row370_window40) row370_window41) row370_window42)
  rw [row370_length]
  exact h

end Seven.GateSheet.beta1betaTransfers16
