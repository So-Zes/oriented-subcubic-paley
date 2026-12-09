module

public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers101

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3174_addresses : Array Nat := (wordBlock 10 60 0x92e4c886378ea268a2278ba2d8b22f8c2318ca338d2388ee3c8fa408fe3d9161c88a0180a058260a82e1284dfb7f20681e0c8360e85e18865fd7fa038120f842148561686a1b7fe0084608 ++
      wordBlock 10 60 0x93e5094655962599927d94a5a94e5b9966b9b2569725e97e609865d99a679a26d9ce759d2789de799ea7b9da4d952578a62a8d6399064291a479221d87a1f88e248da438822b9124992a25 ++
      wordBlock 10 60 0xad2b5ae2beb1294a569ca96a4a9ea6a2a92a469da7aa8a0a8ba32a9a3684a3a8fa5a97a7e85a4299a62a0a867ea0e86a1e93a6a9ba8aa3a02819fe88a266e9be4e98a639a66a9c2719ca7c ++
      wordBlock 10 60 0xbcf01c0ae5bd2fdc0f04b72ddb7ae6b9eecbd6f6b3edaabaafafec0b42b6b16d2b46aaaaeacac2b1adeb9aeabbb06c2b4eb2af2bdb0ec6b1ec8b32cdb3ac9b2acbb52d6b5ed5b62d9ab6b3 ++
      wordBlock 10 60 0xcc711c4b1bc9f32c1f13c531cc7728c230fc5716c7b1fca72ac832bc2f09c2b0ec5f18c8722cb32dc1706b7ee8ba6f7b82f9beafebfedbb86e2bb6eebe300b8eeabaeefbc2f1bcafbbf2e4 ++
      wordBlock 10 60 0x2589d26c9e270912188722c7e2207d2248c2008a1ec7c1fc8220c81210851bc701e47a1a0771e0761b8631906519c661a46a1b06b1b4711c8731d474c672ecbf0cc3710c6b23c9325c9b30 ++
      wordBlock 10 60 0x348d3350d5364cc368c9334b62f0bf304b42d4bd2e0b92f8c02e8c2314c3310b72ecac2c4aa2bcad2b8b32c8a12809f28ca4298a529ca92a0ab2c0a226099248932548f250972688d23890 ++
      wordBlock 10 60 0x3e0f93f8ff414f03d8fa4010641cf13ed013c8f73f10240d083cd04424f43f50a3d4db370dd37ce238ce4394e639ce83acec3b4ee3bce03a4de384ea358d7360c7318c8328cb338cf340d1 ++
      wordBlock 10 60 0x4e93d4f9415094b569594d9384ed435314d56d5c4e51244d1e4b12d4b92f4c1144551f499314591748121495274a13242d0e461224cd1948d344d50c43d104691b4a50d4451c475244a92b ++
      wordBlock 10 60 0x5fd855916b5b97659577605785f17b60961589635a16659d695b16f5e57d60d845b5705cd725d1755c56a5114e575455194f5415154953579475515557d374f13f52149559605014a55d58 ++
      wordBlock 10 60 0x755d46cdb46d5b86edc0711c270dc573dc66b1b063d9067dad645a0691a562194685a66258a6559666597661a76a1ae6bd8662d8c6499a689a961d8d66d9c68daa6ad8e64d9e6757a5f980 ++
      wordBlock 10 60 0x7b5d676dde791e5799ea7b9f275dd8765dc77de0785e279de87adef7cddd7a5ec7c1f17d1f57d9f77e1f9769fa78dbc741b66e5bd6f9c7721c9729cb731d174dd26c5b76e9bf705cd6c9ce ++
      wordBlock 10 60 0xf43f0e8390bc300b8320d0370d43609c25098280a8290b02b0c4330b41b08c190681d0781c07c20084220901305012058150601700c07030040200d038000140903c0a004060080b04011 ++
      wordBlock 10 39 0x5b180611745e17c621705514c54158581645a15c4c1344e13c50144401044210c451184712049128521104b0ec3e0e03c).toArray

theorem row3174_length : List.length beta1betaModes.m1068.bad = 819 := by decide +kernel

theorem row3174_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1068).kinds (stencil GateBits.models[3]! 3174).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad row3174_addresses 0 100 = true := by decide +kernel

theorem row3174_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1068).kinds (stencil GateBits.models[3]! 3174).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad row3174_addresses 100 100 = true := by decide +kernel

theorem row3174_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1068).kinds (stencil GateBits.models[3]! 3174).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad row3174_addresses 200 87 = true := by decide +kernel

theorem row3174_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1068).kinds (stencil GateBits.models[3]! 3174).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad row3174_addresses 287 70 = true := by decide +kernel

theorem row3174_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1068).kinds (stencil GateBits.models[3]! 3174).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad row3174_addresses 357 59 = true := by decide +kernel

theorem row3174_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1068).kinds (stencil GateBits.models[3]! 3174).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad row3174_addresses 416 53 = true := by decide +kernel

theorem row3174_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1068).kinds (stencil GateBits.models[3]! 3174).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad row3174_addresses 469 48 = true := by decide +kernel

theorem row3174_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1068).kinds (stencil GateBits.models[3]! 3174).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad row3174_addresses 517 44 = true := by decide +kernel

theorem row3174_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1068).kinds (stencil GateBits.models[3]! 3174).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad row3174_addresses 561 41 = true := by decide +kernel

theorem row3174_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1068).kinds (stencil GateBits.models[3]! 3174).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad row3174_addresses 602 39 = true := by decide +kernel

theorem row3174_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1068).kinds (stencil GateBits.models[3]! 3174).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad row3174_addresses 641 36 = true := by decide +kernel

theorem row3174_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1068).kinds (stencil GateBits.models[3]! 3174).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad row3174_addresses 677 35 = true := by decide +kernel

theorem row3174_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1068).kinds (stencil GateBits.models[3]! 3174).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad row3174_addresses 712 33 = true := by decide +kernel

theorem row3174_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1068).kinds (stencil GateBits.models[3]! 3174).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad row3174_addresses 745 32 = true := by decide +kernel

theorem row3174_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1068).kinds (stencil GateBits.models[3]! 3174).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad row3174_addresses 777 30 = true := by decide +kernel

theorem row3174_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1068).kinds (stencil GateBits.models[3]! 3174).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad row3174_addresses 807 12 = true := by decide +kernel

theorem row3174 : Transfer.Receipt (stencil GateBits.models[3]! 1068) (stencil GateBits.models[3]! 3174)
    beta1betaModes.m1068.bad beta1betaModes.m3174.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩,row3174_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3174_window0 row3174_window1) row3174_window2) row3174_window3) row3174_window4) row3174_window5) row3174_window6) row3174_window7) row3174_window8) row3174_window9) row3174_window10) row3174_window11) row3174_window12) row3174_window13) row3174_window14) row3174_window15)
  rw [row3174_length]
  exact h

end Seven.GateSheet.beta1betaTransfers101
