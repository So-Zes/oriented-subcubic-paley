module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers132

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3728_addresses : Array Nat := (wordBlock 10 60 0x8d2368761f87a208862288e248962789a2886e1c86a1985e188360e8421283e118260a84e158521682e0c81a0581e088060280e047fe007edfc7bdf07c5f27f5fe7d5f67cdf47ddf87e5fa ++
      wordBlock 10 60 0x4410f3d8f5400ff40d04409014250a3e4fa3dcf8415074190842d0d4310e36cdc374de38ce4384e2380df394e63b0eb3a4ea39ce83c4f23c0ef3b4ee8be308a62a8ae2d8b22e8c6328ce35 ++
      wordBlock 10 60 0x57145511334c93d4f1344d541501435092f4dd364fd3e4c1314e5384ed3a4892147d2044d1448d244ad2c461154591749928495274a52a4651b4691c4b92d449114791d3d0f33ecfc3f4fe ++
      wordBlock 10 60 0x60181621896318d641915a56a591655ad6c5cd74599675b56e5bd705e1775a1715c9755d9795e95f57963589615815154d505494651d575594852555551595614a52d4c5354f5395b5755a ++
      wordBlock 10 60 0x6d1b56c5b76e5b66e1b06c9b36edba6f1be6f5bf699aa6a5ac6b9ab6b59e67da0685a3695a2691a869d9264d966699465d9b67195661996757b5f18260d8a62d7d61185619876398f5f97f ++
      wordBlock 10 60 0x180801c0904012044130681c06c1d7adec7b5ee795e679de87a5ea77de0791e3785e2775de76ddc75dd9761da729cb74dd4739cf745d0749d5759cc735c7719c5711c9721c0705c3709af ++
      wordBlock 10 60 0x14051148530d0350a4280c0310dc360a8380e4401043b0f43a0f02c0b42b0cc320f83f10c4209025098270b82f0781f000010280b008030300d0501505817010050380f080210601908823 ++
      wordBlock 10 60 0x2689d2787d1f87f1d8792006f1b8771c4701e8721cc64194671987c1ec6b1a0691a86d1b0751d0781745f1705e12049128601844c12c54154631884d160591384f15c5616c5a1104511847 ++
      wordBlock 10 60 0x354d82b4ae2ccb92d0b5284a22e8bb2bcb22d8a428cb0298a52f0bd29ca82a4aa2acac2c4b82dc8724492224882289425893254812088b2309b2708d238972609f2808420c852188f24099 ++
      wordBlock 10 27 0xcc334ce348d3358d92f8bf300c133cda308c3310c535cca32cc631cc8324d0344d4).toArray

theorem row3728_length : List.length beta1betaModes.m2808.bad = 567 := by decide +kernel

theorem row3728_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2808).kinds (stencil GateBits.models[3]! 3728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2808.bad beta1betaModes.m3728.bad row3728_addresses 0 100 = true := by decide +kernel

theorem row3728_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2808).kinds (stencil GateBits.models[3]! 3728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2808.bad beta1betaModes.m3728.bad row3728_addresses 100 100 = true := by decide +kernel

theorem row3728_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2808).kinds (stencil GateBits.models[3]! 3728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2808.bad beta1betaModes.m3728.bad row3728_addresses 200 87 = true := by decide +kernel

theorem row3728_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2808).kinds (stencil GateBits.models[3]! 3728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2808.bad beta1betaModes.m3728.bad row3728_addresses 287 70 = true := by decide +kernel

theorem row3728_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2808).kinds (stencil GateBits.models[3]! 3728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2808.bad beta1betaModes.m3728.bad row3728_addresses 357 59 = true := by decide +kernel

theorem row3728_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2808).kinds (stencil GateBits.models[3]! 3728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2808.bad beta1betaModes.m3728.bad row3728_addresses 416 53 = true := by decide +kernel

theorem row3728_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2808).kinds (stencil GateBits.models[3]! 3728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2808.bad beta1betaModes.m3728.bad row3728_addresses 469 48 = true := by decide +kernel

theorem row3728_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2808).kinds (stencil GateBits.models[3]! 3728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2808.bad beta1betaModes.m3728.bad row3728_addresses 517 44 = true := by decide +kernel

theorem row3728_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2808).kinds (stencil GateBits.models[3]! 3728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2808.bad beta1betaModes.m3728.bad row3728_addresses 561 6 = true := by decide +kernel

theorem row3728 : Transfer.Receipt (stencil GateBits.models[3]! 2808) (stencil GateBits.models[3]! 3728)
    beta1betaModes.m2808.bad beta1betaModes.m3728.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row3728_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3728_window0 row3728_window1) row3728_window2) row3728_window3) row3728_window4) row3728_window5) row3728_window6) row3728_window7) row3728_window8)
  rw [row3728_length]
  exact h

end Seven.GateSheet.beta1betaTransfers132
