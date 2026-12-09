module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers161

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row4716_addresses : Array Nat := (wordBlock 9 60 0xd56b70d8bcb6331b94c76231f90c8e4b2795c3e271583c26172f98b2dcae373bfe02bf60b0dd2f37ab35b6dd75b159ed169b7dc2c76abddf2c976c0e0ad76cbc5defd7d ++
      wordBlock 9 60 0xec767b7daeb75f9dc2e473393cae5ef77fc0e0f0f89c5df71b8fbbde7379fd0da6d765b9dd6c35fb1d9edb6fb8d66af5da4cfe8335a1d3e8b47a5d36a3339bce6773da9 ++
      wordBlock 9 60 0x491d0f480422290a8945a351c8f40a190e884620906753b1dd20913d9f4f87e399e4f07f391a4d46c359bce06d371c7bbdef0f8fc9e7f4797cde2eff83abd4ee747a5d3 ++
      wordBlock 9 60 0x69b558ec86532d9ccf68369bac462b6db8be6b2e16ebb5d2f568b55b2e578b259a4d2ea34ea914aab5327940a7542a5549c4fa8544b14c26932ad562595c944aa6d5eb0 ++
      wordBlock 9 60 0x84c0a070d873f61eff7f402151085c3222fa7dbe5f0f67bba9daee77bc1e4f37abadd8f17a39dbcdf723a1d2e070b8dc4e57330586c26bb617ed960351a2d264b318ccd ++
      wordBlock 9 60 0x9e4d6773d9b4de71399d50e85489f4fe8f45a35068144954ae512998cca593097cb65d22924964d1e90486471f894622f198dc6a39138ec524f168abf20f01824160d08 ++
      wordBlock 9 60 0x158803e21178b85a2c1806c38120884c28170b0602a0d0703c200a058301206040000607008100a02ae576bd58add66b555ab55ea953a6d4a9d51a7d42994ba4d2a6734 ++
      wordBlock 9 60 0x2d16cb85d30198d06730990c4632f17cca43200f47c3f25134a0482492c984e278e474442091c8a461d8f084321c0dc62361a8cc6828148a84424128984e230d0743c19 ++
      wordBlock 9 9 0x5129150ac532a95cb059).toArray

theorem row4716_length : List.length beta1betaModes.m3096.bad = 489 := by decide +kernel

theorem row4716_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3096).kinds (stencil GateBits.models[3]! 4716).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3096.bad beta1betaModes.m4716.bad row4716_addresses 0 100 = true := by decide +kernel

theorem row4716_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3096).kinds (stencil GateBits.models[3]! 4716).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3096.bad beta1betaModes.m4716.bad row4716_addresses 100 100 = true := by decide +kernel

theorem row4716_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3096).kinds (stencil GateBits.models[3]! 4716).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3096.bad beta1betaModes.m4716.bad row4716_addresses 200 87 = true := by decide +kernel

theorem row4716_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3096).kinds (stencil GateBits.models[3]! 4716).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3096.bad beta1betaModes.m4716.bad row4716_addresses 287 70 = true := by decide +kernel

theorem row4716_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3096).kinds (stencil GateBits.models[3]! 4716).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3096.bad beta1betaModes.m4716.bad row4716_addresses 357 59 = true := by decide +kernel

theorem row4716_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3096).kinds (stencil GateBits.models[3]! 4716).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3096.bad beta1betaModes.m4716.bad row4716_addresses 416 53 = true := by decide +kernel

theorem row4716_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3096).kinds (stencil GateBits.models[3]! 4716).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3096.bad beta1betaModes.m4716.bad row4716_addresses 469 20 = true := by decide +kernel

theorem row4716 : Transfer.Receipt (stencil GateBits.models[3]! 3096) (stencil GateBits.models[3]! 4716)
    beta1betaModes.m3096.bad beta1betaModes.m4716.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row4716_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row4716_window0 row4716_window1) row4716_window2) row4716_window3) row4716_window4) row4716_window5) row4716_window6)
  rw [row4716_length]
  exact h

end Seven.GateSheet.beta1betaTransfers161
