module

public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers136

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3738_addresses : Array Nat := (wordBlock 11 60 0x9ab35a5acb69652c65a4b396f2e25d4b99792ee5ecbe98d30e624c598530663cc89812fe4949192d2564bc9892924e44c8a91d2364848f91723241c8490b21a43c888ef1e63c47a8f71f63e47e8ff20640482 ++
      wordBlock 11 60 0xa0f42284d0aa1743286d0ea2944e87d10a2344a8ad169b135e6ecde9b336a6e4db94d29653ca99512aa564ab95d2c256caf93326a4ec9e93926e514a193f282524a399333a67ccb995336664d09a334e6a4d2 ++
      wordBlock 11 60 0xa9b53aa7d50aa354aa9d54aab55aabd58ab356a79cf59e93da6fce09c338a71ce49cb39a73ce89d53b274ceb9db3ba77cf09e33ca8bd18a3346a8dd1c9ef3e27ccfa9f73f27ecfe9ff40280d04a0540e82d06 ++
      wordBlock 11 60 0x3cc794f19e43d27a8f41e73da7b8f61eba3b47a8fd20a4348e91524a4b49a93d28a534aa95d2da594ba97d30a634ca99d34a6b4da9bd38a734ea9dd3ca7b4fa9fd40a8350aa1d44a8b51aa3d48a9352aa5d4c ++
      wordBlock 11 60 0x4688cd1b2354708dd1ca3a4788ed1f24047a8fd0e21b43a8790fa2044489110a2345089d1522944c894ea1d33a2748ec1d73aa758ee1db3b2768f79f03e27c8fa1f33ea7d8fc1f73f47e4ee9de3be780f09e2 ++
      wordBlock 11 60 0x4c4985322634ca999342674d29a93626e4d69b5392714e89cd3826f4148250620b41c83507a1142084d0921642a8510c217434864fe1fb3fa7fcff20040481100a0340c81503a084588ad1722d4608c917a31 ++
      wordBlock 11 60 0x540a894faa154ca9551aa454eaa1292514aa95129a574ac9652c25b4b49712ea5f4bc9812124149092923a494869152224649892d2724d49e9413b2754ee9e13d2794f89ed3f2804fa9fd41281508a1941a85 ++
      wordBlock 11 60 0x5b2b696dadc5bab796fae05c2b89722e65c6b9573ae95d0ba977af05d6bb1772ed524a4549a9451ca354828f534a654aa96530a5d44287518a254528b564ac559ab4536a714ea9e554ab1582ae552aad57aad ++
      wordBlock 11 60 0x648c8993328630c698bb19636c718eb1e640c7d66ace59eb4168ad25a6b515aab6576af55e2be570ae95bab957eb0160ac2586b1162ac658eb2164aca596b3178af25e6bd57a2f65eebe17cafa5aab596bad8 ++
      wordBlock 11 60 0x676cf19eb3e67ed01a0b42686d11a2b4768cd21a5b4c692d29a6b4f6a2d4da73506a4d51aab5661ac3983b08612c298630b5fcbed7e2fd5fec0181301606c118330561ec4188b12626c518ab16646c8592b27 ++
      wordBlock 11 60 0x6c6d91b2b576b0d65b4b6a6d6db1b6b706e2dc9b9b746dcdbdbab766eede1bdb7c6fadf9bfb796f4e01c0b8270ae19c3b88712e0dc23666ceda194b2a65acb995b2c65ecc198b32666cd19ab3666ece19cb3a ++
      wordBlock 11 60 0x716e29c7b8e722e41c6b8c756ea9d6bac75eeb9d83b1766ec9dabb4772ee1db3b7774eeddfbc0782ef9e13c4786ef5de3ca792f19e2bc7790e8dd13a5748e99d3ba1740ea5d435a6b6d71aeb5e6bed81b0b62 ++
      wordBlock 11 60 0x7a4f39e6bf17e4fe1fcbf67eefd5fd3fb7e8fcdfebfc80500dffbfe8010060240581502e0440980f019f2be67cefa1f13e17c8f8df4bea7d8fadf6bee7e0fbdc9b9272ae51cbb96732e61cdb9a73ae7dce39e ++
      wordBlock 11 60 0x8a91562c4308630ca19c3486b0da1bc398710ea1dc3c87b0fa1fc4488b10220c4288711a23c1082303607c0c81d0620cc1382b04a0a41782cf59eabd37a8f61ebbda7b2f6deebdc7bcf81efbcb798f41e7bd1 ++
      wordBlock 11 60 0x8df1c6384728e71d23ac768bf1822dc5d8b917a344678c318e314648cb19a144298550ae1642d85d0be0d41b8390760f42083f0861342784508e12c248911262744f89712a2644d8a31422cc5a8a514e2b457 ++
      wordBlock 11 60 0xdc1cc390700e21d43a0770ec1e43c07b0fa1e83e07f1021f840083104218420851142244388811822c4708d12023c4909412224c4b09513025c4d0991382784d89d0aa1502b8560b216234c6a8d71b63646e ++
      wordBlock 11 60 0x941342604f09c148298500a2004000030040140200601001c0480a01802c0680f0220380801202804c0a8170320580c01b03a0680e05c0b416c2f0600ba17c310610cc194318640d019c358690d41b43786c ++
      wordBlock 11 60 0x17e300610c418230c628af1642cc5a0b01622d45b01f03c084100230440941202704c0a41402b0540b41602f05c0c4180330640d81b83406a0e41c03b0740f41e03f07c10420043084114220480921182384b ++
      wordBlock 11 60 0x194344680d21a633c670d41aa318638c9190384718e01c439c730e41ca3a0760eb1d23a86b0d91b63686b8d81b83746f0df14428c520a114a298538a81542a4560ab15c2b45009f1742e45b8b817a2f85d8bc ++
      wordBlock 11 60 0x1da3b8780ef1e43c47b8f81e63d07a8f62204388791822e4588a91b23247c8e91c2344808f1122284448992124448c9212624a49c9492b2504a8811011fe4008410720840c831052124288590c21a32c660cd ++
      wordBlock 11 60 0x2e65d0ba9762ee5e0bc97a2f65f0bf1802fa5fcc093b2744b89792c25a4c09893626e4c8999352684e49c14b298538a694f2a2540a913c2805049e93f27c510a2943284518a39482925287d0f91f83ec7e8fe ++
      wordBlock 11 60 0x38a718e39c8392728e59cc39a73ce71d02a6550aa9562ae560ac95a2b6570af15d2c6590b015f2c2588c1184306614c418930e618c518c320638c598d32263cb29662ce5a0b496a2d65b0b716d2de5c0b9171 ++
      wordBlock 11 51 0x648c999432a658cb998332668cd99c33a678cf9a0342688d19a434a698d39a83526b0d69aa3566b8d79b03626c8da1b336a6d8db9b83726e8de1be3806ecde9bf382708e19c4).toArray

theorem row3738_length : List.length beta1betaModes.m2766.bad = 1371 := by decide +kernel

theorem row3738_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 0 100 = true := by decide +kernel

theorem row3738_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 100 100 = true := by decide +kernel

theorem row3738_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 200 87 = true := by decide +kernel

theorem row3738_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 287 70 = true := by decide +kernel

theorem row3738_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 357 59 = true := by decide +kernel

theorem row3738_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 416 53 = true := by decide +kernel

theorem row3738_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 469 48 = true := by decide +kernel

theorem row3738_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 517 44 = true := by decide +kernel

theorem row3738_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 561 41 = true := by decide +kernel

theorem row3738_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 602 39 = true := by decide +kernel

theorem row3738_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 641 36 = true := by decide +kernel

theorem row3738_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 677 35 = true := by decide +kernel

theorem row3738_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 712 33 = true := by decide +kernel

theorem row3738_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 745 32 = true := by decide +kernel

theorem row3738_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 777 30 = true := by decide +kernel

theorem row3738_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 807 29 = true := by decide +kernel

theorem row3738_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 836 28 = true := by decide +kernel

theorem row3738_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 864 28 = true := by decide +kernel

theorem row3738_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 892 27 = true := by decide +kernel

theorem row3738_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 919 26 = true := by decide +kernel

theorem row3738_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 945 25 = true := by decide +kernel

theorem row3738_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 970 25 = true := by decide +kernel

theorem row3738_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 995 24 = true := by decide +kernel

theorem row3738_window23 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1019 23 = true := by decide +kernel

theorem row3738_window24 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1042 23 = true := by decide +kernel

theorem row3738_window25 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1065 22 = true := by decide +kernel

theorem row3738_window26 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1087 22 = true := by decide +kernel

theorem row3738_window27 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1109 22 = true := by decide +kernel

theorem row3738_window28 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1131 21 = true := by decide +kernel

theorem row3738_window29 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1152 21 = true := by decide +kernel

theorem row3738_window30 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1173 20 = true := by decide +kernel

theorem row3738_window31 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1193 20 = true := by decide +kernel

theorem row3738_window32 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1213 20 = true := by decide +kernel

theorem row3738_window33 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1233 19 = true := by decide +kernel

theorem row3738_window34 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1252 19 = true := by decide +kernel

theorem row3738_window35 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1271 19 = true := by decide +kernel

theorem row3738_window36 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1290 19 = true := by decide +kernel

theorem row3738_window37 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1309 18 = true := by decide +kernel

theorem row3738_window38 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1327 18 = true := by decide +kernel

theorem row3738_window39 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1345 18 = true := by decide +kernel

theorem row3738_window40 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2766).kinds (stencil GateBits.models[3]! 3738).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad row3738_addresses 1363 8 = true := by decide +kernel

theorem row3738 : Transfer.Receipt (stencil GateBits.models[3]! 2766) (stencil GateBits.models[3]! 3738)
    beta1betaModes.m2766.bad beta1betaModes.m3738.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩,row3738_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3738_window0 row3738_window1) row3738_window2) row3738_window3) row3738_window4) row3738_window5) row3738_window6) row3738_window7) row3738_window8) row3738_window9) row3738_window10) row3738_window11) row3738_window12) row3738_window13) row3738_window14) row3738_window15) row3738_window16) row3738_window17) row3738_window18) row3738_window19) row3738_window20) row3738_window21) row3738_window22) row3738_window23) row3738_window24) row3738_window25) row3738_window26) row3738_window27) row3738_window28) row3738_window29) row3738_window30) row3738_window31) row3738_window32) row3738_window33) row3738_window34) row3738_window35) row3738_window36) row3738_window37) row3738_window38) row3738_window39) row3738_window40)
  rw [row3738_length]
  exact h

end Seven.GateSheet.beta1betaTransfers136
