module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers163

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row4728_addresses : Array Nat := (wordBlock 10 60 0x71dd1741a76f1bb72da5751d2755d36bdae6b1ad729bd6f9cc735ce6cdb56e5b76d1b66e9b86fdc8725d7759b0705c070dc2711cf66da1679936499565197659996619a689a367da06759c ++
      wordBlock 10 60 0x771dd761da7c1f17edfa795e7799d97f1fd7f9ff78ddb7ae0280de0785e27a9f47c9f87d9f37d5f97de0080604791e87a605819ed81e0882e09829ee7bdec6a9ab6a1a9691a66c9b1715c6 ++
      wordBlock 10 60 0x92e4c946529665a97a5d99e5f98262986639a2238920d83a0f896268b62b8aa2e8b231832328d2338521684e118421584a1c86a198761b8a622886358da1e85e1f8821889e288c22f779df ++
      wordBlock 10 60 0x9ee6ba0e84a0a8ba2289a328a9f68d9de7a9e6809e286a1e76a5295a063996e5c99a418fe408fa3b8f23d8de3a9124593a5093e539523890a579625595a659aa699924391a479364a92249 ++
      wordBlock 10 60 0xa6a9ba769ea8ea4abaaaaaeacab697a6299a96a6aceafac2b1acabaad296aeebdaf2a7b02a8adebfafaa9ad6b6a86b8ae6a29b26e9b692a3e90a4e919fe7ea16739be709d6719d272a3a7c ++
      wordBlock 10 60 0x2509524c96290a31e08d270802048e23c7f228470fc40120491685b18446104421284b13c501585711443110511485d170651886614c541545819c5e17c6018c681304d138591929ca7ea0 ++
      wordBlock 10 60 0x374de2e8b82e4df380d1348b42ecc836cc3370711f07d1ec841c87321c8921888214911f8921ac6c1b46a1c069260992689727c9d278771d89b284a2280901d0751b86f208831e47a22c8c ++
      wordBlock 10 60 0x394e7388ec3acea3d0e3390ee3cce93c4ef3c0ad2b8ab2b0a72a0c0304be2fccc32ccd2ccb22a4c7314c6354c2340ce33caa2bcda35cd9358d82dcb02c4b5310b6294a6350d32f0bd324ca ++
      wordBlock 10 60 0x48523438f73e0f53d8fb3f52d4b92f4b1034091645d1840101430fe4750641d054210d4ad13451153e4fa4791f4711b411124651a4290b495094992743d10445284c1294a8ed3c8e13a0e6 ++
      wordBlock 10 60 0x5896459d5956d5c599685a55d5795f58d655a9495194e53d50545535155755958529525515551d4b5314d521424c9374d5364e1314fd404f53e4d1434e5414e93b4f1444ccff3f12048924 ++
      wordBlock 10 60 0x2c0a0240e0400c0340f044020000100c0701808010056399163d906298d62d8c60d826258560587619886117d6017f5f9775d57c5d9745e9795ed785b56c5cd6f5ad725c1715b95a58161 ++
      wordBlock 10 45 0x330dc3e0d4380e83c0d83d0e43b0d0290b8270ac300b0310a82d0bc320a02007c1e0842408c2509822048160741405c1a060150641b07013).toArray

theorem row4728_length : List.length beta1betaModes.m3082.bad = 705 := by decide +kernel

theorem row4728_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3082).kinds (stencil GateBits.models[3]! 4728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3082.bad beta1betaModes.m4728.bad row4728_addresses 0 100 = true := by decide +kernel

theorem row4728_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3082).kinds (stencil GateBits.models[3]! 4728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3082.bad beta1betaModes.m4728.bad row4728_addresses 100 100 = true := by decide +kernel

theorem row4728_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3082).kinds (stencil GateBits.models[3]! 4728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3082.bad beta1betaModes.m4728.bad row4728_addresses 200 87 = true := by decide +kernel

theorem row4728_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3082).kinds (stencil GateBits.models[3]! 4728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3082.bad beta1betaModes.m4728.bad row4728_addresses 287 70 = true := by decide +kernel

theorem row4728_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3082).kinds (stencil GateBits.models[3]! 4728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3082.bad beta1betaModes.m4728.bad row4728_addresses 357 59 = true := by decide +kernel

theorem row4728_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3082).kinds (stencil GateBits.models[3]! 4728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3082.bad beta1betaModes.m4728.bad row4728_addresses 416 53 = true := by decide +kernel

theorem row4728_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3082).kinds (stencil GateBits.models[3]! 4728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3082.bad beta1betaModes.m4728.bad row4728_addresses 469 48 = true := by decide +kernel

theorem row4728_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3082).kinds (stencil GateBits.models[3]! 4728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3082.bad beta1betaModes.m4728.bad row4728_addresses 517 44 = true := by decide +kernel

theorem row4728_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3082).kinds (stencil GateBits.models[3]! 4728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3082.bad beta1betaModes.m4728.bad row4728_addresses 561 41 = true := by decide +kernel

theorem row4728_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3082).kinds (stencil GateBits.models[3]! 4728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3082.bad beta1betaModes.m4728.bad row4728_addresses 602 39 = true := by decide +kernel

theorem row4728_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3082).kinds (stencil GateBits.models[3]! 4728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3082.bad beta1betaModes.m4728.bad row4728_addresses 641 36 = true := by decide +kernel

theorem row4728_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3082).kinds (stencil GateBits.models[3]! 4728).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3082.bad beta1betaModes.m4728.bad row4728_addresses 677 28 = true := by decide +kernel

theorem row4728 : Transfer.Receipt (stencil GateBits.models[3]! 3082) (stencil GateBits.models[3]! 4728)
    beta1betaModes.m3082.bad beta1betaModes.m4728.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row4728_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row4728_window0 row4728_window1) row4728_window2) row4728_window3) row4728_window4) row4728_window5) row4728_window6) row4728_window7) row4728_window8) row4728_window9) row4728_window10) row4728_window11)
  rw [row4728_length]
  exact h

end Seven.GateSheet.beta1betaTransfers163
