module

public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers88

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3012_addresses : Array Nat := (wordBlock 10 60 0xe1b87e278bddf7ce0782e0f78de77ddfb84e2b76deb69daf6ddcb74d8765d9366dbb6fd8b63dc373dd767da36adb371d834cd5f59d6b4dd3b52d7f53d6f54d575cd7b4fd5b50d774bd4758 ++
      wordBlock 10 60 0xf37cef43cfeafacec3b1efbb2ed3b8ee7baef3a9eb7aeecfb5edbb7eefbdeabafe9fa1e9ba8e4b93e5f96e6798e6b9ce53a2e3395e6fa3e379de7b9fe83a5e938ee4391e3f85e237bdff80 ++
      wordBlock 10 60 0x569635a56a5cd74fbbf5f73e9fbff7f77e3fa3eafc3f1fcbf3fd3f6fe3defafdff83e1f8be4f97e6f9fecfb7dbf17c8f27caf2fccf47d3f53d6f1bd7effd2f63c0f1fd5f67daf07c3f13c2 ++
      wordBlock 10 60 0x64d9b67d85619875394f5415456d5c5916b5b16d5d5765dd415094354555559575755e57d655b96f5c1785e5445154651d525616058562599675a1715c97a5ed7c521495294b5314d54d59 ++
      wordBlock 10 60 0x6c1af6d5b66e5a76a5a86adaa705c76ddc2721b86e9bb6f5bc6f9c3725ca6c5b26cd9665d99661a0621895f97d6559c685916419a689a3601815fd8a6758260d846499e62d8c6358e63d94 ++
      wordBlock 10 60 0x815d2781ee7be07819d37c1d4755e57c5fb731cb759e67c9f37f1fd821cd75dd9769d8785e879dea7a5f47d9f57f9ff825ce741cf745db771e278deb701bf715c4695a6691ac6d1c66b5ae ++
      wordBlock 10 60 0x90e4b95a5798a0f83a12842118661887a238922a8ae1f86a1b8721d8822589a2c8be218c20b8320d8b62e8c6138561485e1688a278a2298020a775de77de47b1ed7ddf87e5fa8060380a04 ++
      wordBlock 10 60 0xac66d9ba6f9c2718ea4591a479225898e649324d9666599a328ee3f9024993a509464f96a5b9765c99e3c92a5294e5497a5f9a2698ce609aa358d241956619ae6c8da398de388f63e90a44 ++
      wordBlock 10 60 0xa1e88a2692a7ea3a9ea89ca739ee8aa4ea99d27c9f67e9fe8ba5295a5a97a62aaaae75a0281a328da3a8fa669aa82a4ab2adabaaf9da9ba72b09de789e67aa0a83a1290a469da7aa1a8aa5 ++
      wordBlock 10 60 0xbc2f2bdae1b92e3b96e6b9eecbb6f3afac5b32d0b46d7b6eb2acebfb02c6b36d2b62dcad2b5b06ceb4ed4adab7b0ac7b22cfb56d9b76b8ae6c9b2ad6b6abaaeec3b12cbb7abcaf685a1aa6 ++
      wordBlock 10 60 0xc8322c8f24ca32ccb72ecbf25c9b29c4f19c6b14c5f0fc6310c5711c4b16c230cbdef8c1709c370ebe6fcbf6fec0700c0b03c1b04c1f0abff0bbeafbba2f1bd2e2ba6f5b7ee0baaebbbaef ++
      wordBlock 10 60 0x5c180780b03c10044120301f0341a0381b02406000010200200c0701005d0b3fd0f48d1345d1b49d0341d1f4acef36cdf38cf333cd339cf735ceb3ec731dc872ac7b31c7f27caf30ccb1b ++
      wordBlock 10 60 0x2003b0f0481384f1705b198671a0761dc781e43d124501445d1e8810fc3e100240c0350d8370e431094320e03a098270b4280b8330d0220a42a0ac2c0bc2304c140541c080160641d0840a ++
      wordBlock 10 60 0x2709b2808b2848c1a46a1ec7c20883108431044a14c521786b1b07d210441144b130541545f1b47e21487218892204611c4d1585716059180611b86f1686218c64194701c4741d4721cc7f ++
      wordBlock 10 60 0x354dc3a4a72a0b42d4b62dcc232ccd330ce33cd6374ea3acec3b4ee3bca92a8b82e4c3310c5318d0344d7378df3c0ab2b0ad348a223494254972389d2609e23c902449627c8a2489326899 ++
      wordBlock 10 60 0x4a93f3e8fb42d114852b4b12d4b9344d5364dd38500fc3f4fe489393c4ae2bcba2ecc7320d3360d9380e1388bc368e3390e5398a32c0b12f4be2fcd436ce73a0a4294a62c8b3300c1324ca ++
      wordBlock 10 57 0xff449134e8f23ccf44010143114455234912f4c13b3d4f640903411054351645d184651a46d25499314c93c4f4f73e10641d0e43d1c49d284cd3e3e5084250a4411d4791f48129).toArray

theorem row3012_length : List.length beta1betaModes.m2526.bad = 1017 := by decide +kernel

theorem row3012_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 0 100 = true := by decide +kernel

theorem row3012_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 100 100 = true := by decide +kernel

theorem row3012_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 200 87 = true := by decide +kernel

theorem row3012_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 287 70 = true := by decide +kernel

theorem row3012_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 357 59 = true := by decide +kernel

theorem row3012_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 416 53 = true := by decide +kernel

theorem row3012_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 469 48 = true := by decide +kernel

theorem row3012_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 517 44 = true := by decide +kernel

theorem row3012_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 561 41 = true := by decide +kernel

theorem row3012_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 602 39 = true := by decide +kernel

theorem row3012_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 641 36 = true := by decide +kernel

theorem row3012_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 677 35 = true := by decide +kernel

theorem row3012_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 712 33 = true := by decide +kernel

theorem row3012_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 745 32 = true := by decide +kernel

theorem row3012_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 777 30 = true := by decide +kernel

theorem row3012_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 807 29 = true := by decide +kernel

theorem row3012_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 836 28 = true := by decide +kernel

theorem row3012_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 864 28 = true := by decide +kernel

theorem row3012_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 892 27 = true := by decide +kernel

theorem row3012_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 919 26 = true := by decide +kernel

theorem row3012_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 945 25 = true := by decide +kernel

theorem row3012_window21 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 970 25 = true := by decide +kernel

theorem row3012_window22 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 2526).kinds (stencil GateBits.models[3]! 3012).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad row3012_addresses 995 22 = true := by decide +kernel

theorem row3012 : Transfer.Receipt (stencil GateBits.models[3]! 2526) (stencil GateBits.models[3]! 3012)
    beta1betaModes.m2526.bad beta1betaModes.m3012.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩,row3012_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3012_window0 row3012_window1) row3012_window2) row3012_window3) row3012_window4) row3012_window5) row3012_window6) row3012_window7) row3012_window8) row3012_window9) row3012_window10) row3012_window11) row3012_window12) row3012_window13) row3012_window14) row3012_window15) row3012_window16) row3012_window17) row3012_window18) row3012_window19) row3012_window20) row3012_window21) row3012_window22)
  rw [row3012_length]
  exact h

end Seven.GateSheet.beta1betaTransfers88
