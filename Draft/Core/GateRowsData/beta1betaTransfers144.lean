module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers144

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3906_addresses : Array Nat := (wordBlock 10 60 0x9ea7b9725e9765f99a679f27e9f67fa3e8ea2e8ca368a9aa6b9826298663992659b66c9be709c66ea4292a46939ca749ce759da77a0e84a1682a06809a6689e678a1e8694a539525595a57 ++
      wordBlock 10 60 0xb16c4b32cdb26cab2ec8b3acfadeb9ae2baaf6bbaf2b4acebfafac0b0695a52b1aca9da7a9fa8297a5aa2a86abab2a3a9ea4aa2a5a9aa9aaaadabeaeac29aa6299a6e9ca22899625a9665b ++
      wordBlock 10 60 0xbeaffbfb00bd2f5bdaf7c0b01c1706c1308c0f07c2b09b76eebbed7b5ae7baee6baae9ba2edbb2f0bc6d5b52dab66d8b6edcb4ad3b7ee1b8ee5b7ae0b8ae4bcaf3b42d1ad6b6b0ec7b0ac6 ++
      wordBlock 10 60 0xd433bcf33dcfb53d5351d5752d5b47d231ac5716c5f1bc731dc7b21c8b13c5326ca32acb325c9f29caf33cd323c9330cbf2dcc72eccb18c671fc82fcbf70ec2f0cc3711c4b0fc42f9beef8 ++
      wordBlock 10 60 0x2f4bf304c3314be300c2310b12ccb02c8a528ca72a4a4288a62a0ad2bcac2b89c274aa2ac9e2809f2849625c982649a26f37ce339ceb3fd0341d1746d0b43d1335cdb49d2f4dd3f4ad334e ++
      wordBlock 10 60 0x424e63a0e73a4e2390e3394eb3b4ea3b0ee3c0f43c8ef3c4f53cce0384f73d8df378d5350d6360d7364db368dd370cd330d1340cf338d3348c8328c932cb52d0c7318b72e4b62e0ba2f0bb ++
      wordBlock 10 60 0x4f5334d1204852248d24495264a1274a52a4b12b4b52e4c12f4c51e47d0c435144550e43d104451645d184691946d1244d1c474fe400ff4050b428f83e50641cfa3ed0240cfc3f50441508 ++
      wordBlock 10 60 0x61d655a96b5c9736017f5f97d59967519485314a5154752d4954d354d95455d565555a5715956d615894151140509435354e56163591395414f5755e4e93b5455257d604c9374e13f4f93c ++
      wordBlock 10 60 0x681a1689a869dc06fd9a66daf6c1ba6f1b96edc3711c1709a5691826158160d84621896318d5b1746458f655936418e651925a1695b5755d997659785e9775e58a62d715c16e5bd7b5f186 ++
      wordBlock 10 60 0x749d3771e1789e5715ca72dd5759de775e3791e77a5eb7b5e67a1ea7b1c671dd77bdee7cdf2725c8731cd739cf6c9b16759f6719e68db66cdb46d5a66a9a96b1ab6f9bd6b9ad6e1b766598 ++
      wordBlock 10 60 0x80a0c8260a82e1c86e1986a1d879f87e60480e1385215862177e9fc7edfd81a0585a1f881ff7fa0d83a2188e2289200806078221283e10845f47d9f57ddda76dd8765e077df17c1d1751d0 ++
      wordBlock 10 60 0x1808008000100701416060170640902c0a0322589a2d8ba378e2398ee3c9324d89e298a22a8be308ea2b8b24691e318ca338d2439425193a4f8f63e8d6368fe4190242912459224992a4b ++
      wordBlock 10 60 0x100431104511c461203b1244a0f03d0f83f104420c0310e02a0ac270c8330e43a0d4340b02e0b42f0d8370a0290400e0481503c0d044130501d06c1f0881c0681e0802108c250902600c01 ++
      wordBlock 10 60 0x21c881d87720c841e47b1e07a1f07d1f8802087f204741d460198651846219c6c1b463190681a46f1c46e1c06a1ac721cc53150521445515c561605a1705916c5e1745f13c501304b1344e ++
      wordBlock 10 15 0x8922c8a23093250952348e2148623c9124092).toArray

theorem row3906_length : List.length beta1betaModes.m1314.bad = 855 := by decide +kernel

theorem row3906_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 0 100 = true := by decide +kernel

theorem row3906_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 100 100 = true := by decide +kernel

theorem row3906_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 200 87 = true := by decide +kernel

theorem row3906_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 287 70 = true := by decide +kernel

theorem row3906_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 357 59 = true := by decide +kernel

theorem row3906_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 416 53 = true := by decide +kernel

theorem row3906_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 469 48 = true := by decide +kernel

theorem row3906_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 517 44 = true := by decide +kernel

theorem row3906_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 561 41 = true := by decide +kernel

theorem row3906_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 602 39 = true := by decide +kernel

theorem row3906_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 641 36 = true := by decide +kernel

theorem row3906_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 677 35 = true := by decide +kernel

theorem row3906_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 712 33 = true := by decide +kernel

theorem row3906_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 745 32 = true := by decide +kernel

theorem row3906_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 777 30 = true := by decide +kernel

theorem row3906_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 807 29 = true := by decide +kernel

theorem row3906_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1314).kinds (stencil GateBits.models[3]! 3906).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad row3906_addresses 836 19 = true := by decide +kernel

theorem row3906 : Transfer.Receipt (stencil GateBits.models[3]! 1314) (stencil GateBits.models[3]! 3906)
    beta1betaModes.m1314.bad beta1betaModes.m3906.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row3906_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3906_window0 row3906_window1) row3906_window2) row3906_window3) row3906_window4) row3906_window5) row3906_window6) row3906_window7) row3906_window8) row3906_window9) row3906_window10) row3906_window11) row3906_window12) row3906_window13) row3906_window14) row3906_window15) row3906_window16)
  rw [row3906_length]
  exact h

end Seven.GateSheet.beta1betaTransfers144
