module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers125

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3660_addresses : Array Nat := (wordBlock 9 60 0xd86a492306831dce83688c444d27084405129199fcff0c860984b2d970ba5e00801da42710ec74170b0e470150a129ce5f7095c160a168b0562a04821f8fd934961d0d ++
      wordBlock 9 60 0x99150a70281cb256502787c3cf87b9a0cf178c0d86f2a94cc660341a84c24ef74c6e341d0e38e291308841ecf5028104a242391892480783a190b018086230391c4e873 ++
      wordBlock 9 60 0x32c220f06793c5e0452210cc46431c421f22908cc651d8e0f4792f970b85f1288c5a2a281481c0d2d20c7a411f763add43e200fcdc7037ca24ef479954ad0582180c333 ++
      wordBlock 9 60 0x5534da89047a391aa652ddaea9a4cd86c0db6e3359cd96d2c966b058b5db0814032d98a2509f4f8a04fb25950080c64d8fb7d3e5cce572168b258349acd50a8489c4d34 ++
      wordBlock 9 60 0xaf25126ae57cdeb6b83bdb6dccf68596c9409fb75bd3d9f5c2de8c45b49a356b62a4ed7abca552c974c2d16b4aa4d8ec4c1612fd80bd5f2150948a39e4f178bbb55acab ++
      wordBlock 9 60 0xa1a49236ab5a9d5145a3209073a9dd9ecc7e3fb0d895caeab15b389cd0684bb5e381bf3ca8a20eb4ca5dc6e4b95d566b4b65bd3a9b55aa1ecf49d4f5d2e6a35254ea55f ++
      wordBlock 9 21 0x157ac2291350a7a1d0d68b4b1d91369adf2f69c4db158d44).toArray

theorem row3660_length : List.length alpha1betaModes.m1351.bad = 381 := by decide +kernel

theorem row3660_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1351).kinds (stencil GateBits.models[3]! 3660).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1351.bad beta1betaModes.m3660.bad row3660_addresses 0 100 = true := by decide +kernel

theorem row3660_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1351).kinds (stencil GateBits.models[3]! 3660).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1351.bad beta1betaModes.m3660.bad row3660_addresses 100 100 = true := by decide +kernel

theorem row3660_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1351).kinds (stencil GateBits.models[3]! 3660).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1351.bad beta1betaModes.m3660.bad row3660_addresses 200 87 = true := by decide +kernel

theorem row3660_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1351).kinds (stencil GateBits.models[3]! 3660).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1351.bad beta1betaModes.m3660.bad row3660_addresses 287 70 = true := by decide +kernel

theorem row3660_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1351).kinds (stencil GateBits.models[3]! 3660).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1351.bad beta1betaModes.m3660.bad row3660_addresses 357 24 = true := by decide +kernel

theorem row3660 : Transfer.Receipt (stencil GateBits.models[1]! 1351) (stencil GateBits.models[3]! 3660)
    alpha1betaModes.m1351.bad beta1betaModes.m3660.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩,row3660_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3660_window0 row3660_window1) row3660_window2) row3660_window3) row3660_window4)
  rw [row3660_length]
  exact h

end Seven.GateSheet.beta1betaTransfers125
