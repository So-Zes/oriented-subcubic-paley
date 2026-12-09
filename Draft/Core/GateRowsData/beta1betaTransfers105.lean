module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers105

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3189_addresses : Array Nat := (wordBlock 8 60 0x473a3c3b463d434245443f3e414038393637333435aeafb0abacada8a9aaa5a6a7a0a3a4a1a29e9c9d9f9a9b969795989992909193948a8e8c8f8d8b ++
      wordBlock 8 60 0x807e7f8182837d7a78797b7c7476777273756f70716c6d6e696a6b6667686564635658575e595f6061625a5b5c5d494f4a5051525354554b4c4d4e48 ++
      wordBlock 8 57 0x2f3230312b2e2c2d1f1e202122242325262729282a1a1b1c1d0d0e0f1110161718191213141500010209080a0b0c0403050607868788848589).toArray

theorem row3189_length : List.length beta1betaModes.m1057.bad = 177 := by decide +kernel

theorem row3189_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1057).kinds (stencil GateBits.models[3]! 3189).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1057.bad beta1betaModes.m3189.bad row3189_addresses 0 100 = true := by decide +kernel

theorem row3189_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1057).kinds (stencil GateBits.models[3]! 3189).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1057.bad beta1betaModes.m3189.bad row3189_addresses 100 77 = true := by decide +kernel

theorem row3189 : Transfer.Receipt (stencil GateBits.models[3]! 1057) (stencil GateBits.models[3]! 3189)
    beta1betaModes.m1057.bad beta1betaModes.m3189.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3189_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row3189_window0 row3189_window1)
  rw [row3189_length]
  exact h

end Seven.GateSheet.beta1betaTransfers105
