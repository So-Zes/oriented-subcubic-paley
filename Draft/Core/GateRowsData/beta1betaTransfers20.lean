module

public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers20

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row384_addresses : Array Nat := (wordBlock 8 60 0xb887b08889b98a8b8c8d858492746d6f7193968f8390917e7bbb7c7d7f818279ba9caaab9b9d9fa0b7a1a29abcb4adb1b5a6aca8a380958e94979e86 ++
      wordBlock 8 60 0x47283a2b2d420c340d3f362627292a4041083d3e464f3b4b3c1a522320154d4e50512122381e1f996e75b270b3b676ae98a46ca5a77a727377a978af ++
      wordBlock 8 60 0x656a55373943352e090a0e066702480345494a4c536854446019645a0b5d621b14110758595b5c1213180f1000692f01252c306b31323324171d1c16 ++
      wordBlock 8 9 0x6661040556575e5f63).toArray

theorem row384_length : List.length (alpha1betaModes.m1125.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1125).kinds)) = 189 := by decide +kernel

theorem row384_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1125).kinds (stencil GateBits.models[3]! 384).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1125.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1125).kinds)) beta1betaModes.m384.bad row384_addresses 0 100 = true := by decide +kernel

theorem row384_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1125).kinds (stencil GateBits.models[3]! 384).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1125.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1125).kinds)) beta1betaModes.m384.bad row384_addresses 100 89 = true := by decide +kernel

theorem row384 : Transfer.Receipt (stencil GateBits.models[10]! 1125) (stencil GateBits.models[3]! 384)
    (alpha1betaModes.m1125.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1125).kinds)) beta1betaModes.m384.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩,row384_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row384_window0 row384_window1)
  rw [row384_length]
  exact h

end Seven.GateSheet.beta1betaTransfers20
