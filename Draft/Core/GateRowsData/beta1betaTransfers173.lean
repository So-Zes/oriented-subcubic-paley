module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers173

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5132_addresses : Array Nat := (wordBlock 9 60 0x904c50296cb61ae1e0f82410ff7f3f4201100801d6ec9449e4d259248e53220e0747a3c88c421f0e86c4e250c8fc784825198c9e4f1783d9eaf479bbe11090703c8e46 ++
      wordBlock 9 60 0x7238d84c1108807238602fdb6da5aad068352090166b281c0962b0138987e3e57ab9a0cf6733598160b91488c76331588c3160b4743b71385c02a1581408ba5cae16eb6 ++
      wordBlock 9 60 0x6034160a74ba9a8d30c065d0e765b28864280c01f2fa7dbf2291590c80341b0381a3b1c8341da4d11108e0905733957cbd0a05592c8170bd78bb1b8da371a6eb723318 ++
      wordBlock 9 60 0x41a1146a2b7dcae370b6dbae973339a09e4eaad52af563fa013a9ed8ec35dafd5eab5bac47a38924830980dc6d42a1a2f166b355eef885c28603101809bcdf773b6552b ++
      wordBlock 9 60 0xa252a9348a3d1a8b9ecfa311a5d2e68f44ad561da793f9f4f52a96552af7fbede6ef75bddcee0e8752b95af57b49a52c15fb2d92c762b0ddaee6935154a89fcae532796 ++
      wordBlock 9 60 0x2d4ef04782c96391c7d46a66330ce66f3bc03ba2f6db7bf5fe5b2cda6ceebb539a4a81414ba63359952a92b75a40a0b8dc53e9fb198bc56271f8ec6f0784713917cbc90 ++
      wordBlock 9 60 0xa853f2390e270cc6624ca6a9d4daf5772f982994ab99248944a168b4cbe5da7d35aad96bd9199414ba660f09a1d01c0de793d61f11a4d29b0d67b3e6170d81c050e845b ++
      wordBlock 9 39 0x4ea737dbe22912a9544e26f66b3de2f2874429d4d369ad66b04d264d26732a9a84964aa954795c932991389b).toArray

theorem row5132_length : List.length alpha1betaModes.m1803.bad = 459 := by decide +kernel

theorem row5132_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1803).kinds (stencil GateBits.models[3]! 5132).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1803.bad beta1betaModes.m5132.bad row5132_addresses 0 100 = true := by decide +kernel

theorem row5132_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1803).kinds (stencil GateBits.models[3]! 5132).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1803.bad beta1betaModes.m5132.bad row5132_addresses 100 100 = true := by decide +kernel

theorem row5132_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1803).kinds (stencil GateBits.models[3]! 5132).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1803.bad beta1betaModes.m5132.bad row5132_addresses 200 87 = true := by decide +kernel

theorem row5132_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1803).kinds (stencil GateBits.models[3]! 5132).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1803.bad beta1betaModes.m5132.bad row5132_addresses 287 70 = true := by decide +kernel

theorem row5132_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1803).kinds (stencil GateBits.models[3]! 5132).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1803.bad beta1betaModes.m5132.bad row5132_addresses 357 59 = true := by decide +kernel

theorem row5132_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1803).kinds (stencil GateBits.models[3]! 5132).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1803.bad beta1betaModes.m5132.bad row5132_addresses 416 43 = true := by decide +kernel

theorem row5132 : Transfer.Receipt (stencil GateBits.models[1]! 1803) (stencil GateBits.models[3]! 5132)
    alpha1betaModes.m1803.bad beta1betaModes.m5132.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩,row5132_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5132_window0 row5132_window1) row5132_window2) row5132_window3) row5132_window4) row5132_window5)
  rw [row5132_length]
  exact h

end Seven.GateSheet.beta1betaTransfers173
