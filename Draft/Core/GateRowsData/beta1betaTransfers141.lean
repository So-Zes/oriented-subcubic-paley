module

public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers141

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3894_addresses : Array Nat := (wordBlock 8 60 0x707172736766636562645d5c5f5e61605554575659585b5a52534e504f514c4d484a494bb5b6b3b4afb0b2b1adaea9aaacaba5a6a8a7a09fa2a1a4a3 ++
      wordBlock 8 60 0x90a0b0c0d000102039e9a9b9c9d969599979892919394908d8c8f8e88898b8a84858786767778797a7b7c7d7e7f80818283747568696a6b6c6d6e6f ++
      wordBlock 8 60 0x424043444546473435383a3639373c3b3d30313233262728292a2b2c2d2e2f21231f222025241c1d1e1415161718191a1b0e0f101112130405060708 ++
      wordBlock 8 3 0x3e413f).toArray

theorem row3894_length : List.length beta1betaModes.m1302.bad = 183 := by decide +kernel

theorem row3894_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1302).kinds (stencil GateBits.models[3]! 3894).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1302.bad beta1betaModes.m3894.bad row3894_addresses 0 100 = true := by decide +kernel

theorem row3894_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1302).kinds (stencil GateBits.models[3]! 3894).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1302.bad beta1betaModes.m3894.bad row3894_addresses 100 83 = true := by decide +kernel

theorem row3894 : Transfer.Receipt (stencil GateBits.models[3]! 1302) (stencil GateBits.models[3]! 3894)
    beta1betaModes.m1302.bad beta1betaModes.m3894.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row3894_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row3894_window0 row3894_window1)
  rw [row3894_length]
  exact h

end Seven.GateSheet.beta1betaTransfers141
