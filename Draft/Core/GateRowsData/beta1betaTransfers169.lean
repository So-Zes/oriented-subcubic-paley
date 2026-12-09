module

public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers169

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5110_addresses : Array Nat := (wordBlock 10 60 0x5214b529476699b741cf50d4404813785e077d45519715c858165986656f5c16e5b56b5b12d4c12f4b92c5013f4ad2a158575e5785dd7d5f17b5e9764a52849c5a16d745d5734992549123 ++
      wordBlock 10 60 0x7b04c135e97a1e77a84a12c4611de5791e3799e212049150554d133685a068da2148535414f140517c5f05094104410050154c931779dd771db765da5394d531d7759d5751d3749d874549 ++
      wordBlock 10 60 0x5942a0ad95650280a5605842609db36c9b16c18a624310c1ad6b1ab6a9a96bdae6a18861d8669da60d03554951695a44d935649916419363db66d5b462d8c0c8336358e1384f7bdee7b5eb ++
      wordBlock 10 60 0x380f6fdbe6f1bd6ec0c0353e4f40a02db86ddba6e5675a9695a0080259665c0601c04015c57195c57d5e574240955856d5a5655708c22080217d1f37c9f50b82f4e13758d645882c0b566 ++
      wordBlock 10 60 0x7ddfb7e81a06c1806555559ce735224852047c1605c41101846151e4751c46c360dc711c0691a06b1a9fd7f11a4651845c64194671986f1b86d1b045110431080200dc2705c470dc000400 ++
      wordBlock 10 60 0x1d87591a45405021d073b76dc1ca88a264490d3a4e46218d5454c1e07c5c1757f5f98360980604601845e17d3c4ed9d6703e0fdc9729c871c3c0f4380e59e67dcb7303a0ec1c075f87e5f6 ++
      wordBlock 10 60 0xc6b1921287a190641483b52d520ad2b4e4f940b42d481374de92e4e9364cbf2fb2007fb46d02ccb21fa8da310440c7d1f0b62de4a9247ba3a91a428fab2ab922471e8791e28aa2cdb37077 ++
      wordBlock 10 60 0x36212846b2ac4fe3f61083e0e834fc3ecfa3e60c82e52944f83dcf63d60a8260881cf23c6068160480e02806003ccf4abaadac2af400ffbfafd7fdfea168421adbb68df38085b5ed6b66d8 ++
      wordBlock 10 60 0x9825f97a659926398a5a9665d9725bad2b321ef3bd25895a5795255354d634cd488e2288620344d287e1e8761c33cd032ccc86e1a8661885e16854cd338d936a1484e92a4f07c1b05c20d7 ++
      wordBlock 10 60 0xbeaf9b2ac92a0a9298a7290a58da358d2338ca318c0a3288b02c62f8ba2d8b0ae2be2b8aabcaecac2b6298a22789b0ac26f7bdaf5be0aa2ae2589253222f1bcaefbbaedbc2ebbaae9bb261 ++
      wordBlock 10 60 0x9d6749ce729e6789c48ca06829fe80a0f18c5ea9aa88b9faa7aa27d9f2a4a8ea6a967b9eb15c5b13c4b11c52c8b1ec5b1ac2b06c4b0ebe22b0fc42c0afebd2270dc330bc3acfb36ceb2ecc ++
      wordBlock 10 60 0x384e2308c3256e2b86e4b8ee08fa3d318c742107b7ede25301c08c932300bff0424c929ba6dc0cca2471ec7f1dc72e7c6c9023c8e284a0ba32027c8d8f23b8ea398e237a829fa8aa19de76 ++
      wordBlock 10 60 0x3bcf04410f26e67998ec3ace93a90e434ee3b69aa6698a5e969023f2e0b93a0e74310b429099c26f26a94a56b5ad899ae6baa7ab8260972789da76b727096394e638ce4a729b300c1310c5 ++
      wordBlock 10 21 0xbc2f4ba2eee5b991444cbe2fd12445164566c9ae6a9a66890a41).toArray

theorem row5110_length : List.length alpha1betaModes.m1845.bad = 801 := by decide +kernel

theorem row5110_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1845).kinds (stencil GateBits.models[3]! 5110).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1845.bad beta1betaModes.m5110.bad row5110_addresses 0 100 = true := by decide +kernel

theorem row5110_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1845).kinds (stencil GateBits.models[3]! 5110).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1845.bad beta1betaModes.m5110.bad row5110_addresses 100 100 = true := by decide +kernel

theorem row5110_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1845).kinds (stencil GateBits.models[3]! 5110).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1845.bad beta1betaModes.m5110.bad row5110_addresses 200 87 = true := by decide +kernel

theorem row5110_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1845).kinds (stencil GateBits.models[3]! 5110).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1845.bad beta1betaModes.m5110.bad row5110_addresses 287 70 = true := by decide +kernel

theorem row5110_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1845).kinds (stencil GateBits.models[3]! 5110).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1845.bad beta1betaModes.m5110.bad row5110_addresses 357 59 = true := by decide +kernel

theorem row5110_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1845).kinds (stencil GateBits.models[3]! 5110).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1845.bad beta1betaModes.m5110.bad row5110_addresses 416 53 = true := by decide +kernel

theorem row5110_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1845).kinds (stencil GateBits.models[3]! 5110).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1845.bad beta1betaModes.m5110.bad row5110_addresses 469 48 = true := by decide +kernel

theorem row5110_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1845).kinds (stencil GateBits.models[3]! 5110).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1845.bad beta1betaModes.m5110.bad row5110_addresses 517 44 = true := by decide +kernel

theorem row5110_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1845).kinds (stencil GateBits.models[3]! 5110).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1845.bad beta1betaModes.m5110.bad row5110_addresses 561 41 = true := by decide +kernel

theorem row5110_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1845).kinds (stencil GateBits.models[3]! 5110).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1845.bad beta1betaModes.m5110.bad row5110_addresses 602 39 = true := by decide +kernel

theorem row5110_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1845).kinds (stencil GateBits.models[3]! 5110).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1845.bad beta1betaModes.m5110.bad row5110_addresses 641 36 = true := by decide +kernel

theorem row5110_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1845).kinds (stencil GateBits.models[3]! 5110).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1845.bad beta1betaModes.m5110.bad row5110_addresses 677 35 = true := by decide +kernel

theorem row5110_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1845).kinds (stencil GateBits.models[3]! 5110).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1845.bad beta1betaModes.m5110.bad row5110_addresses 712 33 = true := by decide +kernel

theorem row5110_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1845).kinds (stencil GateBits.models[3]! 5110).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1845.bad beta1betaModes.m5110.bad row5110_addresses 745 32 = true := by decide +kernel

theorem row5110_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1845).kinds (stencil GateBits.models[3]! 5110).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1845.bad beta1betaModes.m5110.bad row5110_addresses 777 24 = true := by decide +kernel

theorem row5110 : Transfer.Receipt (stencil GateBits.models[1]! 1845) (stencil GateBits.models[3]! 5110)
    alpha1betaModes.m1845.bad beta1betaModes.m5110.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩,row5110_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5110_window0 row5110_window1) row5110_window2) row5110_window3) row5110_window4) row5110_window5) row5110_window6) row5110_window7) row5110_window8) row5110_window9) row5110_window10) row5110_window11) row5110_window12) row5110_window13) row5110_window14)
  rw [row5110_length]
  exact h

end Seven.GateSheet.beta1betaTransfers169
