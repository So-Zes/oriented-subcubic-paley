module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers183

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5202_addresses : Array Nat := (wordBlock 10 60 0xb0ac3b168aa3290a3a8ba3691a3e9ba72abab282a0e92a4e9da7aadabeb3ac6aeac2b4aca84a1694a5697a5a98a669fa86a5a8ea0a8aa6a92b5ada86a1ea7aa2aaaa6baae6b7ae288a269a ++
      wordBlock 10 60 0xc0f04c1f05c1b09bbaefbc2f1baeeabcaf3bb2edba6d8b72dab82deb76dbb86dfb66e2b8ed2b4ed6b52d5b5ee4b96e8b9ae7b1ac9b22bbaf2bdafebeb1ecdb2ed1b3eccb2ad0b3ac1b02c4 ++
      wordBlock 10 60 0x44d15415063c50a4210c4390941d0b4351a465174611b470fe3ff19c6b1dc7b17c631fc831bc7316c3b0fc4f12c5315c330dc4311c2ef8bdef5bdb0abeefdbff01bf2fec0302c22f4be6fa ++
      wordBlock 10 60 0x5414e53d23489214a52a4b52f4b9304913c4f51d4792047d324c5344d9334d5264a12549d2b4b1384dd3b4e53a3d4f33dcf93d0f23d8f8401014090440cf03e8fb3f4fc44910451164450f ++
      wordBlock 10 60 0x5b1886258761963589705c9715cd755dd745d9615816759168599655a5785e57a5ed5f5a96b51146515475555454d5c56d485294952d57565565615e575515495a5013f5053e509435354c ++
      wordBlock 10 60 0x71db66e1b76e5d0745d4755ab6e9bb701c16a5aa6358c6298b6559c6799d67da06858e63d906599865d996699b689a36459364994695a46a1a669d805f583615815f97c609845fd6e5bd6d ++
      wordBlock 10 60 0x7ddf8765da76ddc78de5791e67f5fe7fe007a5eb79de87a9ec7b5ef7b9f0759d7761dd779f17c9bd6fdbc6f9cf739cc735d274dae6bdac6c1ad6c5b36c9b46d5c2711ca721c3715cb725c6 ++
      wordBlock 10 60 0x8a2268b22e89e258ae2d8f23b892238c22f8761c87e1e86e1a88222886198621083e1484e178461283a0d85a1580e0180a0481e0581a0882e098320a77de0785e27cdf57e5fb7d1f67e9fc ++
      wordBlock 10 60 0x9fa799ee7d9fe80a0664996609864a92e4c93a5094a4d93e5194e6298e5495a5a9725595e5b976589665e97e4490e4591a498fe4092247906428fa3d8d2328da388ce318d6378ea398aa29 ++
      wordBlock 10 60 0x902109422098230340c04c1203c110381007c020000100c1a0641c0781b0742001804014070541705016060080280902e689a66e9c2749da6f9c6759de729ce6a9ae6699e6c9b6789ea7c ++
      wordBlock 10 60 0x190661705b1304b1384d17c601785d13c51140521505614c55160571685910844104431184a120451244709c280a82c0a42b0e0370f83d0b8300b42f1003f0c4320f03b0e43a0cc350d036 ++
      wordBlock 10 60 0x2808d23087218892208e2408f244a228ca42949225093254972649b2609a2587d1f87f2007c1ec8320881184621a06a1b86c19c691b46b1d06f1c4791d4701c87a1d8731e0772148418c65 ++
      wordBlock 10 60 0x394e3398e93b4e7334ce3b8ef344d3348d4360d92c0b22d8ba2c4b32dcbb2d0b52e0b9298a72a0a92f0bd31cc6320aa2acbe300c2310bf304c3314ca324ac2b8ad2bc9d27c9c2788b228a1 ++
      wordBlock 10 21 0xcb330cf340d5358d7368dc378e036cdd37ce13a8eb388e43a0ec).toArray

theorem row5202_length : List.length beta1betaModes.m2610.bad = 801 := by decide +kernel

theorem row5202_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2610).kinds (stencil GateBits.models[3]! 5202).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2610.bad beta1betaModes.m5202.bad row5202_addresses 0 100 = true := by decide +kernel

theorem row5202_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2610).kinds (stencil GateBits.models[3]! 5202).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2610.bad beta1betaModes.m5202.bad row5202_addresses 100 100 = true := by decide +kernel

theorem row5202_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2610).kinds (stencil GateBits.models[3]! 5202).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2610.bad beta1betaModes.m5202.bad row5202_addresses 200 87 = true := by decide +kernel

theorem row5202_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2610).kinds (stencil GateBits.models[3]! 5202).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2610.bad beta1betaModes.m5202.bad row5202_addresses 287 70 = true := by decide +kernel

theorem row5202_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2610).kinds (stencil GateBits.models[3]! 5202).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2610.bad beta1betaModes.m5202.bad row5202_addresses 357 59 = true := by decide +kernel

theorem row5202_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2610).kinds (stencil GateBits.models[3]! 5202).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2610.bad beta1betaModes.m5202.bad row5202_addresses 416 53 = true := by decide +kernel

theorem row5202_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2610).kinds (stencil GateBits.models[3]! 5202).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2610.bad beta1betaModes.m5202.bad row5202_addresses 469 48 = true := by decide +kernel

theorem row5202_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2610).kinds (stencil GateBits.models[3]! 5202).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2610.bad beta1betaModes.m5202.bad row5202_addresses 517 44 = true := by decide +kernel

theorem row5202_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2610).kinds (stencil GateBits.models[3]! 5202).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2610.bad beta1betaModes.m5202.bad row5202_addresses 561 41 = true := by decide +kernel

theorem row5202_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2610).kinds (stencil GateBits.models[3]! 5202).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2610.bad beta1betaModes.m5202.bad row5202_addresses 602 39 = true := by decide +kernel

theorem row5202_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2610).kinds (stencil GateBits.models[3]! 5202).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2610.bad beta1betaModes.m5202.bad row5202_addresses 641 36 = true := by decide +kernel

theorem row5202_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2610).kinds (stencil GateBits.models[3]! 5202).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2610.bad beta1betaModes.m5202.bad row5202_addresses 677 35 = true := by decide +kernel

theorem row5202_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2610).kinds (stencil GateBits.models[3]! 5202).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2610.bad beta1betaModes.m5202.bad row5202_addresses 712 33 = true := by decide +kernel

theorem row5202_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2610).kinds (stencil GateBits.models[3]! 5202).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2610.bad beta1betaModes.m5202.bad row5202_addresses 745 32 = true := by decide +kernel

theorem row5202_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2610).kinds (stencil GateBits.models[3]! 5202).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2610.bad beta1betaModes.m5202.bad row5202_addresses 777 24 = true := by decide +kernel

theorem row5202 : Transfer.Receipt (stencil GateBits.models[3]! 2610) (stencil GateBits.models[3]! 5202)
    beta1betaModes.m2610.bad beta1betaModes.m5202.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row5202_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5202_window0 row5202_window1) row5202_window2) row5202_window3) row5202_window4) row5202_window5) row5202_window6) row5202_window7) row5202_window8) row5202_window9) row5202_window10) row5202_window11) row5202_window12) row5202_window13) row5202_window14)
  rw [row5202_length]
  exact h

end Seven.GateSheet.beta1betaTransfers183
