module

public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers61

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2540_addresses : Array Nat := (wordBlock 11 60 0x58eb5d6eae15e6bd17aaf6556acd7c2ac56cb35722d95cea99572b1598be964ac05a4bc161ad65beb416daec5b4bb553aaf560b71792aa564ad55229e544a854fa9d528a5d4d295546a814da9c530a954b299 ++
      wordBlock 11 60 0x698c1990b3c658d0da7b3d600c1586b0f620cc57eb02614ae55d2ea576af15f2bd5deb05612d4590bdd652f956eb3972ae655aae175acf57eb5565aa85b0b79712e3568ba174ad15dcb4d702f1552b1162ac6 ++
      wordBlock 11 60 0x650ca994b4262ecb997b45612c618cb47636c9595b48676c518ab4d60ec397db4b626c718eb1f63cccd9a33666ad297fb04618ce19cb3e602d05a731665ad118933068cbf1992fe606c2d8431a692c99a0311 ++
      wordBlock 11 60 0x788e31d5bbd726ee1bab94744ec9bc395748ecddab536a4d55aa36c6dcd6daf3676d0da5b6b576c8da9b7b746a2d61b0b656e4dcdafb606c6d41ae35d6b2d99b8b6b6e0d59ad362640cdd91323674c919fb27 ++
      wordBlock 11 60 0x712ea5c6bac774df1cd39b762df9bfb9d77ce01c0b8374ae19de38b77ee11e1baa78af25bdb8f71ce45c839975ceb5d83af772eedbeb9c73ce7de03c66eee8dbcba66f4e61d43b6724f05c1397742eddc2ba7 ++
      wordBlock 11 60 0x817031f7c07813039fdc127f2ff60140a820fa9f73d17a8fb5ebbe47d2f75ef3df7c0f31eabeb796f39eb3d87c2f95f13e67a4f4dedbdc794f35f3bd07b4fb1e7bd97c6fa1d0376784f1de4396768e1dc438a ++
      wordBlock 11 60 0x1222404b89412a2bc5089f13a248500a8136270558ac11c288580aa11a298538ad15c24c548a3132268520a512c27847898806fd5fb3f77f0fc5ff4007e4fd1fe401827019f83f37f4ffe0440d82303e02405 ++
      wordBlock 11 60 0x1d63506e0d81c037c710e116a38c5c0b716c2e45d0cd1c82ec5e0c71ca3985f0cf1ce3a06d8b21ba34c690d61bc310670c61983446a8da1d42c4610c81a03a4600b4166324628d71d82fc650d91da304658c3 ++
      wordBlock 11 60 0x1e845c8b1192303e08d11b2424747e0fb1fc3e87e90f1de4408f8f11e441c888f525244894100214494951132404088711e24649c770ff20841878108212470910f61e64907b901216430930f9206434828bd ++
      wordBlock 11 60 0x2c64c4a9934296518a695725a4b8a114929e540a89522ba578af9602644ec9f1452ca5989994a2ce4d89e1402aa4aca715825e520ad1302725709d13d28851c9c14126a4fcaa1592b650ca61562584dc8a115 ++
      wordBlock 11 60 0x2e25c8b81742e668cd217632c5a4cc197334664b599b2d85b4bd18b338674be1a12f65d4bf99232867cc098f322654b41792fc60cc398a33c5f4b518c2ee5bcc6978304618c81883125b8c018531c588b0964 ++
      wordBlock 11 60 0x3c06acd61c83ac6bcec1da3726c0e61cd34a6ecd39b637a738ed9dc3ba778d41b236e6fce01c138473cea9a93666e0e39d03c26b4e49b4396748eb9d337c750ef9ca3b2698de1ba3a26c4da9aa30864cd01a2 ++
      wordBlock 11 60 0x3ca79900a114387e4fd9e83c481cf21ef3e87f0fe9fe3fe80d06a0e41e8410d9e7404848f4a1442a7acf91f642c7b0f99f740a860fc2064328790021342e874f89f543478cfd2083d4810f69c3388718e29ae ++
      wordBlock 11 60 0x4a09452aa5249c95127a4448290922a4849a8bd1ca4348c8ed1e23d47e8dd1c24b4988d91823148e925252334648d51a24047c8e915a2d45c8a91422c45289d10a2444487d13223440894f820941482d061ee ++
      wordBlock 11 60 0x518a3947a904ec9dd3d280510a4949a7b4f8a193ea874f2a0941a8450aa254527e4fea3540a914e696d2d25c4ba995332714e49a5352614d89d12c2624c89a13726f4e09792fa604ce9592ba634da96535a53 ++
      wordBlock 11 60 0x6e0d42303d0720ec1702c0540981382d0520c0178310640901282805606c0b81e03a07c0c019034084100230440540b01c0160300800e024010030080220000981400e0340480a01e008028010069e145a75 ++
      wordBlock 11 60 0xfe1cc378660e016c2f0600c81a42e06a0d61b4370620c61a03886c0c21743905f0ce194290590ae1302d04f0a01442684e0a814c2a8560b00d0218490881141e03e090128198380741002104707e10425836 ++
      wordBlock 11 24 0x1061d0428860fa2203a8790fc200408891162303b8780f621c450820f81d84207a).toArray

theorem row2540_length : List.length beta1betaModes.m3052.bad = 1044 := by decide +kernel

theorem row2540_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 0 100 = true := by decide +kernel

theorem row2540_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 100 100 = true := by decide +kernel

theorem row2540_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 200 87 = true := by decide +kernel

theorem row2540_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 287 70 = true := by decide +kernel

theorem row2540_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 357 59 = true := by decide +kernel

theorem row2540_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 416 53 = true := by decide +kernel

theorem row2540_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 469 48 = true := by decide +kernel

theorem row2540_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 517 44 = true := by decide +kernel

theorem row2540_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 561 41 = true := by decide +kernel

theorem row2540_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 602 39 = true := by decide +kernel

theorem row2540_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 641 36 = true := by decide +kernel

theorem row2540_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 677 35 = true := by decide +kernel

theorem row2540_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 712 33 = true := by decide +kernel

theorem row2540_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 745 32 = true := by decide +kernel

theorem row2540_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 777 30 = true := by decide +kernel

theorem row2540_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 807 29 = true := by decide +kernel

theorem row2540_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 836 28 = true := by decide +kernel

theorem row2540_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 864 28 = true := by decide +kernel

theorem row2540_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 892 27 = true := by decide +kernel

theorem row2540_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 919 26 = true := by decide +kernel

theorem row2540_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 945 25 = true := by decide +kernel

theorem row2540_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 970 25 = true := by decide +kernel

theorem row2540_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 995 24 = true := by decide +kernel

theorem row2540_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 1019 23 = true := by decide +kernel

theorem row2540_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3052).kinds (stencil GateBits.models[3]! 2540).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad row2540_addresses 1042 2 = true := by decide +kernel

theorem row2540 : Transfer.Receipt (stencil GateBits.models[3]! 3052) (stencil GateBits.models[3]! 2540)
    beta1betaModes.m3052.bad beta1betaModes.m2540.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row2540_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row2540_window0 row2540_window1) row2540_window2) row2540_window3) row2540_window4) row2540_window5) row2540_window6) row2540_window7) row2540_window8) row2540_window9) row2540_window10) row2540_window11) row2540_window12) row2540_window13) row2540_window14) row2540_window15) row2540_window16) row2540_window17) row2540_window18) row2540_window19) row2540_window20) row2540_window21) row2540_window22) row2540_window23) row2540_window24)
  rw [row2540_length]
  exact h

def row2544_addresses : Array Nat := (wordBlock 9 60 0xaed86c565b75b6773ca6cf69d3e9fcd66d459a5028d5296d5e71379ccea9147a4d2a592f994c2634ca8d0ea75497556ad44ac5069f42a84ce9726944aa472492ca65727 ++
      wordBlock 9 60 0xc7e5b2f99c4e473188ca61b158bc663b1b95cd66f2192c9d9eef78bcdbef570b35c6d172c060ab569b55aed973ba5d6ed59b058f0b64bf5ff035ec1e12b75fbdd72f97d ++
      wordBlock 9 60 0xec72fa9cdee73b9fd1e875fadd3ecf6b71bee2f2351a9cfe837fa1d1703479dda6c783c2e270f39a4d2e9f4db9de71f3daddaedb6faad76bf61abd96b367baddef78d87 ++
      wordBlock 9 60 0x1c13472442a930401e0f8a0582b1808842241189452331309c5a2e178c4682a1a8cbbfebf078bd9edf87cbd1eff8f87c7e4f2f9bddf3f3fd3d3eaeef7b99d2eaf6f93ca ++
      wordBlock 9 60 0x43998d87334210d46b391b4dc8132208ca83339dce08a459088c502a138b45b2e174a25e2b92cb2521d0d886452791c904a24960ac4029984763c1e9887c3f2097c6e60 ++
      wordBlock 9 60 0x56af15eb05eac580b8572e596cc53a4148a35329524914a24d3ca04ca753e9a4aa5942a24c25d369c3e1f5187e471fcf0793da24e880479a4e263379d4ec8d3d2150c88 ++
      wordBlock 9 60 0x7cbbde0e86cb55c4e96d36dbadc71b91cae7733a9acde6fb85c0eb7635db0c469b519ac26733d8ad06534950aa5aaf968b760afd86c663b2590d1592cd52ba55ab16cbb ++
      wordBlock 9 60 0x301c100402800020201c763f1e90c8a411b8bc62331a8e44e29168ac461d0d87c42250a84c32170883c1a0af1793cde8f57d3edf8fd80c09fced7fc01dcf67bc0e08f8 ++
      wordBlock 9 21 0x190d8703a170c06822140a8582013090281e0d07024180b).toArray

theorem row2544_length : List.length beta1betaModes.m3004.bad = 501 := by decide +kernel

theorem row2544_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3004).kinds (stencil GateBits.models[3]! 2544).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3004.bad beta1betaModes.m2544.bad row2544_addresses 0 100 = true := by decide +kernel

theorem row2544_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3004).kinds (stencil GateBits.models[3]! 2544).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3004.bad beta1betaModes.m2544.bad row2544_addresses 100 100 = true := by decide +kernel

theorem row2544_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3004).kinds (stencil GateBits.models[3]! 2544).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3004.bad beta1betaModes.m2544.bad row2544_addresses 200 87 = true := by decide +kernel

theorem row2544_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3004).kinds (stencil GateBits.models[3]! 2544).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3004.bad beta1betaModes.m2544.bad row2544_addresses 287 70 = true := by decide +kernel

theorem row2544_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3004).kinds (stencil GateBits.models[3]! 2544).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3004.bad beta1betaModes.m2544.bad row2544_addresses 357 59 = true := by decide +kernel

theorem row2544_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3004).kinds (stencil GateBits.models[3]! 2544).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3004.bad beta1betaModes.m2544.bad row2544_addresses 416 53 = true := by decide +kernel

theorem row2544_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3004).kinds (stencil GateBits.models[3]! 2544).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3004.bad beta1betaModes.m2544.bad row2544_addresses 469 32 = true := by decide +kernel

theorem row2544 : Transfer.Receipt (stencil GateBits.models[3]! 3004) (stencil GateBits.models[3]! 2544)
    beta1betaModes.m3004.bad beta1betaModes.m2544.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row2544_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row2544_window0 row2544_window1) row2544_window2) row2544_window3) row2544_window4) row2544_window5) row2544_window6)
  rw [row2544_length]
  exact h

end Seven.GateSheet.beta1betaTransfers61
