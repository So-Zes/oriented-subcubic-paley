module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers178

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5186_addresses : Array Nat := (wordBlock 10 60 0x8421280a038360a82e06816078120c83a1385209821fa7edfd7c5f27c1ef7fe017fa007cdf47d5f67ddf97e1fc75dd9761da77de079de876ddc785e27a5eb7a9ec775de78de5791e67b5ee ++
      wordBlock 10 60 0x320c732cbf344d0300c42dcb8314cf338c1330b92e8c6334bb2f0bd2f8c230cc932a328ce318c22e8be2d8b21a8661b8721d87a2489a2589e2a886208a2298ae1f88a23862178561683e11 ++
      wordBlock 10 60 0x45d19401023fd0146d1c40d043e4f83e9054190b4311f3ecfc4390d3acec3b8ed3c0ef3dcf33c8f43c4e5398f53d8e93a8e73a0d7358e3360d936cda374dc378df380e1388e434cd4354d2 ++
      wordBlock 10 60 0x5394f549535715d51d4651145541515795f5893a4ed49521314c12e4bd354c93349125499274a1294d92c4b52a4ad344751e48520421074410f44512489233f8fd4290944d15451164611a ++
      wordBlock 10 60 0x5f57c5f98b6316c5b5745d563591765dd7f605806098d63967595665e17960d846158661d885a1695e9896293c4f54a5314b53555551605855756556561394dd384f93f5695b5054050943 ++
      wordBlock 10 60 0x701c7721c170dc2711b86ddba6e5a96a9b06c9af6c5b46cdac6b9ab6b5b66d5a5699a869da3691a16899f6819b6718f645926419d679936559665197665986696e5c16f5c56a5ad725cd7b ++
      wordBlock 10 60 0xb42c0b82b0bc300581f084200881806817064320c4130481c06c0100003008060100501c090200c0280b0340e0400f045cb731cf745d0749cd739c9729d3755d4759c5719bc6edbd6fdbe ++
      wordBlock 10 60 0x1805816465190681a46619c5b168380dc4f1384511051148531405615c3911c4911848154540fc410f84012c4d1284c0ec3a0d8350f43c10c42090230781d098250a82809c290d03305414 ++
      wordBlock 10 60 0x2488f2409124c94258952749e25c98284a2268991f07b1c06f20884204831c472214861d0731d4761f47e2348e1b0781e8791dc88228872246e1b47f2008b2305d1785f1706a1ac6218c61 ++
      wordBlock 10 24 0x28ca4294a629ca82ccb42bcb02d4b62a4aa2acac2c4b22b4ae26c9c27ca0).toArray

theorem row5186_length : List.length beta1betaModes.m2646.bad = 564 := by decide +kernel

theorem row5186_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2646).kinds (stencil GateBits.models[3]! 5186).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2646.bad beta1betaModes.m5186.bad row5186_addresses 0 100 = true := by decide +kernel

theorem row5186_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2646).kinds (stencil GateBits.models[3]! 5186).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2646.bad beta1betaModes.m5186.bad row5186_addresses 100 100 = true := by decide +kernel

theorem row5186_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2646).kinds (stencil GateBits.models[3]! 5186).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2646.bad beta1betaModes.m5186.bad row5186_addresses 200 87 = true := by decide +kernel

theorem row5186_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2646).kinds (stencil GateBits.models[3]! 5186).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2646.bad beta1betaModes.m5186.bad row5186_addresses 287 70 = true := by decide +kernel

theorem row5186_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2646).kinds (stencil GateBits.models[3]! 5186).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2646.bad beta1betaModes.m5186.bad row5186_addresses 357 59 = true := by decide +kernel

theorem row5186_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2646).kinds (stencil GateBits.models[3]! 5186).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2646.bad beta1betaModes.m5186.bad row5186_addresses 416 53 = true := by decide +kernel

theorem row5186_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2646).kinds (stencil GateBits.models[3]! 5186).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2646.bad beta1betaModes.m5186.bad row5186_addresses 469 48 = true := by decide +kernel

theorem row5186_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2646).kinds (stencil GateBits.models[3]! 5186).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2646.bad beta1betaModes.m5186.bad row5186_addresses 517 44 = true := by decide +kernel

theorem row5186_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 2646).kinds (stencil GateBits.models[3]! 5186).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2646.bad beta1betaModes.m5186.bad row5186_addresses 561 3 = true := by decide +kernel

theorem row5186 : Transfer.Receipt (stencil GateBits.models[3]! 2646) (stencil GateBits.models[3]! 5186)
    beta1betaModes.m2646.bad beta1betaModes.m5186.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row5186_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5186_window0 row5186_window1) row5186_window2) row5186_window3) row5186_window4) row5186_window5) row5186_window6) row5186_window7) row5186_window8)
  rw [row5186_length]
  exact h

end Seven.GateSheet.beta1betaTransfers178
