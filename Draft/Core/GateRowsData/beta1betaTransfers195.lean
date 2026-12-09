module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers195

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5376_addresses : Array Nat := (wordBlock 10 60 0xb66d4b56dfb86e0b8adcb6ecfb3aebbb6ecbba9da7ac5b1ec4b1a9fa82bfb06beb02bbaf6b7ae2baaf2b9b0ac3a86a2acab4ac6b3abab0aaaabab6afab2c8b26a7aa6a3a92a6aa2a5ad6b6 ++
      wordBlock 10 60 0xc32f9beefabf2f6bd71dc7b1fbff00c1706c6f1cbfafdc4f15c5316c0703c0b04c5f18c671abdef8ba6eab2acbb6adeb76e3b92f0bbee5b9ee6ba2f1bcaf3bd2ccb36d0b46d2b4ed8b5ad7 ++
      wordBlock 10 60 0xd5757cfb3fd8363d9764d9b41d035ad6f59d6361d8b5ed7f24c973acef36c8f22c9b34cd72ecb32bcb72fca32ac9f29cc331c8321cdf38ce73ccf733ccb11c4b08c270fc2b07c3710c3b0b ++
      wordBlock 10 60 0xe4f95e7fa0e4391db76edef7ce0f74dcb73dd776de77ada76ae1385daf6cdbf71dc37fe0780e0b86df77eddf78d4b53d9f68d334dd735dd1742d0f44d2b49d2f46d1f48d3b50d3f51d5356 ++
      wordBlock 10 60 0x394df39ce83a4ea3acec398f74010b4250a3cd0141904415034090c434f43e0fd3ecfc3e8f93f8ff3d8f541d08e2f8ce87a2e5b87e2397e6389e2b8de67a3e938ee3f9de6b9be739ee4b94 ++
      wordBlock 10 60 0x4ed384e52e4bd3f5054351540509445191c4750e4a12a4a51043d1544d174651645118469124451b479204892647d2148d27491253b4ee3bcf03c4f2364da36cdc374de360e0384e238ce4 ++
      wordBlock 10 60 0x611825fd7b5f583601815414f5314d539485254a52d5454d585695e571575655d56d5154962591685996158d675956b5a96057d69559554c1314ad2d4b1474f13e4f5324d1364e9334d537 ++
      wordBlock 10 60 0x709c37318f6258a62d8c6358e64191651956719e689a06759f68da1649936919b669a569dab6a5a66a1ac6a99765998665795e96c5b56e5c5735dd755c9745e1765bd7061586621875f17e ++
      wordBlock 10 60 0x7c1e478df57ddf47d9f87e5d1749d3751d7781df785d5759dc76ddd789da765d8779ad6b9af6c1b16c9b36d1b56d9b7711c6721ca715c7725cb735ce73dd06e1b96e9bc6f9c06edbd6fdc1 ++
      wordBlock 10 60 0x8862088a1484e16856238922d8c62e8ca308d22f8ce368d6388de007fe0d8320e80e02806088260581e04819fc7edfe7f60b82a1084a0f845e879dea7b9e97b5eb7b1e6795f37c9fa7c5ef ++
      wordBlock 10 60 0x9b66b9be6c9c25494e759da739d2599765a97a5b97e5c9823d8fa47922459264692a408fe418e63a8f23b9124390a4b9364c93a5093e1d87a1c86e2889e268aa258a6178621986a2c8ae1f ++
      wordBlock 10 60 0x8050128ba328da3a8fa4690a4a93a5e94a6295a5a779e287a2289a2a99a6a799ea9ba727da067ea0a7b9fe7ca0285a1a83a12629866498e5595a57962719ca669a26599e5194a6a9a66e ++
      wordBlock 10 60 0x1b46f1b814054080240a02c0c0180703c100441204c0d0381b0681d070330c82d090200a02e094210a42f0b022078260a82307c270ac1906017058310c0360d0380e8370d4390ec0100003 ++
      wordBlock 10 60 0x1e8741d47e1fc802047d1f03f100411083c0f43e118471204910c44114511404a12c5c15c5317461168561485b180581505e188591545f18c651904f1384d130711c0681986a1b06919c6b ++
      wordBlock 10 60 0x23c892288b2308d21c88208832108521898264912409d284a52a49c280a42a09f28ca72b4aa2ac9e288a62b09224c9b268ae2bc95250b12ccb52dcb02c8b42d897258731c8781e4771d87b ++
      wordBlock 10 33 0xc8324d234cd4354d635cca32ccc334ce33cd0344b82e4c631cc4314c230cba2ecbc2f4bf2f8c03048e).toArray

theorem row5376_length : List.length beta1betaModes.m1138.bad = 933 := by decide +kernel

theorem row5376_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 0 100 = true := by decide +kernel

theorem row5376_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 100 100 = true := by decide +kernel

theorem row5376_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 200 87 = true := by decide +kernel

theorem row5376_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 287 70 = true := by decide +kernel

theorem row5376_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 357 59 = true := by decide +kernel

theorem row5376_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 416 53 = true := by decide +kernel

theorem row5376_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 469 48 = true := by decide +kernel

theorem row5376_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 517 44 = true := by decide +kernel

theorem row5376_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 561 41 = true := by decide +kernel

theorem row5376_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 602 39 = true := by decide +kernel

theorem row5376_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 641 36 = true := by decide +kernel

theorem row5376_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 677 35 = true := by decide +kernel

theorem row5376_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 712 33 = true := by decide +kernel

theorem row5376_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 745 32 = true := by decide +kernel

theorem row5376_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 777 30 = true := by decide +kernel

theorem row5376_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 807 29 = true := by decide +kernel

theorem row5376_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 836 28 = true := by decide +kernel

theorem row5376_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 864 28 = true := by decide +kernel

theorem row5376_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 892 27 = true := by decide +kernel

theorem row5376_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1138).kinds (stencil GateBits.models[3]! 5376).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad row5376_addresses 919 14 = true := by decide +kernel

theorem row5376 : Transfer.Receipt (stencil GateBits.models[3]! 1138) (stencil GateBits.models[3]! 5376)
    beta1betaModes.m1138.bad beta1betaModes.m5376.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row5376_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5376_window0 row5376_window1) row5376_window2) row5376_window3) row5376_window4) row5376_window5) row5376_window6) row5376_window7) row5376_window8) row5376_window9) row5376_window10) row5376_window11) row5376_window12) row5376_window13) row5376_window14) row5376_window15) row5376_window16) row5376_window17) row5376_window18) row5376_window19)
  rw [row5376_length]
  exact h

def row5382_addresses : Array Nat := (wordBlock 10 60 0x7de16855fe7fe0a826178621a865fc7f607819e0785d4755c0719c871dc9789e3729cb705cc735d6761d7765bf769db791e6795e7711d2709d373dd0745ce70dc5775de77ddc7a5ea7ade8 ++
      wordBlock 10 60 0x87a338ca1f882278a2358d2378da2f8c22589a318fe3e906409264888e248f63c8b62e7b1ed7e1f980e027c1f27c5f38420f7e9fb84a117d1f58160484e147b9ef8060082e0c83a0d821f6 ++
      wordBlock 10 60 0x97a6c9ba6b9b64f98a61946509625d9724d93a4b9326498e66996679a25394a749ce5b9825f9da7596a729be709c65795a559524390a1b872298aa2188a2b8b2388e63b8ea4591e4491a1d ++
      wordBlock 10 60 0xb06c2b0eadab2c4b16c6b1e93a5694a5a8ba3297a62799ea779e29ba727c9ee7e9f683a129da7a85a1a9fa8289a2a87a2299a6aa4a9682a06809fea1a368ea4692a3e90a8aa392a599aa69 ++
      wordBlock 10 60 0xb7ee0bdaf2bdef3bd2f5b6ef8be6e8ba6fabeefcbf6dcb9ae7b86e2bfaffb42abb3acfabaa6abeb2aceb4adab5adeb8ae6c8b26aaa9ea8aa6baaeebeaf2bdafecab2ed1b4ab1ac2cdb32c0 ++
      wordBlock 10 60 0x1bc6b1a8721c4751c06d1b0731d0681a45d17862184651905c18c6619c5a16c6017c4e13c54154501445615c581645214ed8b4ed9baaebb76debb2edb8edab92e5bbaf0bbef1b52d5b5ad7 ++
      wordBlock 10 60 0x340cf2ccb4368d92a4aa2c4b230cc426c9c2749e284a228ca427ca0268902449224c942549625c982648f2308d20c8421c88238852188b20881228891f47e2007f1dc781ec7c1e8791d86e ++
      wordBlock 10 60 0x3b0eb3e0fa3dcf937ce03b8ed390e33c0ef3d0f3398e5294a62b4ae320c7348d12bcb02d8b52fcc0328c9350d329ca82e0b7304c2358d52e8b9330cb338cd2f0bb2acac2f8bd360d7314c6 ++
      wordBlock 10 60 0x4f1394e93b519454c5324cd344dd384d5364511341905459154310e42d0d3f0fd3f8fb4410f40502449113fd0042107461174110346919429093a0e73c8f1370dd378db3d8f5384e23a8e9 ++
      wordBlock 10 60 0x51d4854951559555795d56959591635715b539505354f5515358961599655815f561575314b49d284a9294f9404f53f4ad2c4b9304bd2d509414751e46d1c5114347d20485224912648d25 ++
      wordBlock 10 60 0x6cdb46d5b66ddb867da06edbc6f5be6e5ba6419263d915f17f5ed805f57e5a9695bd705d1735c5726398d5a1675ad6c5d5795d97a5e1776058261983611855b56e631896298b61d885254a ++
      wordBlock 10 60 0x5c16064180541406c1a04c120701d02c0a03c0e0441000001008030100501807020090300d6559668da4685a264d946759e65d996619a695a669da96a9a86adac66d9c6bdb06b5b16b9b2 ++
      wordBlock 10 48 0x118471284b1304d12049100410fc3e10843110450ec3a0e4380c8330d0350d8370f43c0bc2e0ac2a0b02d0c43009c260a42808c2207c1e0842009424).toArray

theorem row5382_length : List.length beta1betaModes.m1144.bad = 768 := by decide +kernel

theorem row5382_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1144).kinds (stencil GateBits.models[3]! 5382).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1144.bad beta1betaModes.m5382.bad row5382_addresses 0 100 = true := by decide +kernel

theorem row5382_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1144).kinds (stencil GateBits.models[3]! 5382).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1144.bad beta1betaModes.m5382.bad row5382_addresses 100 100 = true := by decide +kernel

theorem row5382_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1144).kinds (stencil GateBits.models[3]! 5382).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1144.bad beta1betaModes.m5382.bad row5382_addresses 200 87 = true := by decide +kernel

theorem row5382_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1144).kinds (stencil GateBits.models[3]! 5382).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1144.bad beta1betaModes.m5382.bad row5382_addresses 287 70 = true := by decide +kernel

theorem row5382_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1144).kinds (stencil GateBits.models[3]! 5382).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1144.bad beta1betaModes.m5382.bad row5382_addresses 357 59 = true := by decide +kernel

theorem row5382_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1144).kinds (stencil GateBits.models[3]! 5382).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1144.bad beta1betaModes.m5382.bad row5382_addresses 416 53 = true := by decide +kernel

theorem row5382_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1144).kinds (stencil GateBits.models[3]! 5382).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1144.bad beta1betaModes.m5382.bad row5382_addresses 469 48 = true := by decide +kernel

theorem row5382_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1144).kinds (stencil GateBits.models[3]! 5382).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1144.bad beta1betaModes.m5382.bad row5382_addresses 517 44 = true := by decide +kernel

theorem row5382_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1144).kinds (stencil GateBits.models[3]! 5382).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1144.bad beta1betaModes.m5382.bad row5382_addresses 561 41 = true := by decide +kernel

theorem row5382_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1144).kinds (stencil GateBits.models[3]! 5382).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1144.bad beta1betaModes.m5382.bad row5382_addresses 602 39 = true := by decide +kernel

theorem row5382_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1144).kinds (stencil GateBits.models[3]! 5382).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1144.bad beta1betaModes.m5382.bad row5382_addresses 641 36 = true := by decide +kernel

theorem row5382_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1144).kinds (stencil GateBits.models[3]! 5382).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1144.bad beta1betaModes.m5382.bad row5382_addresses 677 35 = true := by decide +kernel

theorem row5382_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1144).kinds (stencil GateBits.models[3]! 5382).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1144.bad beta1betaModes.m5382.bad row5382_addresses 712 33 = true := by decide +kernel

theorem row5382_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1144).kinds (stencil GateBits.models[3]! 5382).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1144.bad beta1betaModes.m5382.bad row5382_addresses 745 23 = true := by decide +kernel

theorem row5382 : Transfer.Receipt (stencil GateBits.models[3]! 1144) (stencil GateBits.models[3]! 5382)
    beta1betaModes.m1144.bad beta1betaModes.m5382.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row5382_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5382_window0 row5382_window1) row5382_window2) row5382_window3) row5382_window4) row5382_window5) row5382_window6) row5382_window7) row5382_window8) row5382_window9) row5382_window10) row5382_window11) row5382_window12) row5382_window13)
  rw [row5382_length]
  exact h

end Seven.GateSheet.beta1betaTransfers195
