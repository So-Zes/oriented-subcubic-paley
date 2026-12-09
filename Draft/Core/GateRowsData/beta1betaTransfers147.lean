module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers147

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3942_addresses : Array Nat := (wordBlock 8 60 0x6465666768696a6b5c5d505152535455565758595a5b4f4e49484b4a4d4c41404342454447463e3f3c3d91928f908e8d818283848b8c8586898a8788 ++
      wordBlock 8 60 0x1f201c1d1e1415161718191a1b0e0f101112130405060708090a0b0c0d000102037d7e7b7c7f807778797a757674727371706f6e6d6c5e5f60616263 ++
      wordBlock 8 27 0x363738393a3b3031343233352c2d2e2f22232425262728292a2b21).toArray

theorem row3942_length : List.length beta1betaModes.m1298.bad = 147 := by decide +kernel

theorem row3942_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1298).kinds (stencil GateBits.models[3]! 3942).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1298.bad beta1betaModes.m3942.bad row3942_addresses 0 100 = true := by decide +kernel

theorem row3942_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1298).kinds (stencil GateBits.models[3]! 3942).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1298.bad beta1betaModes.m3942.bad row3942_addresses 100 47 = true := by decide +kernel

theorem row3942 : Transfer.Receipt (stencil GateBits.models[3]! 1298) (stencil GateBits.models[3]! 3942)
    beta1betaModes.m1298.bad beta1betaModes.m3942.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row3942_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row3942_window0 row3942_window1)
  rw [row3942_length]
  exact h

end Seven.GateSheet.beta1betaTransfers147
