module

public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers72

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2953_addresses : Array Nat := (wordBlock 8 60 0x392d9db00a409a17b1bf1d25aa9fbd1132bc2b15373f1f35162c3821aead310394931996b9a1a029acab0c3bb6b597a68e8d10b4b3a7b88887099c9b ++
      wordBlock 8 60 0x223e1b368f99af063d343c2aa2083305a4008c9e980b0704a31a95bb0f30202f188b2841910224a5b2a82627902e23be92ba141e0e8a01130d893a12 ++
      wordBlock 8 60 0x625cf073d5dc50475a4f6c4668f5caee7143767280427ddfc4d1d0d2db6bcfe4e3e2f384d35bc2e1c6c8c7ed7ec54ec1e56ec075c359d764e9a9b71c ++
      wordBlock 8 60 0x7f7a70de614a7882796fdd53ccf27748cb586d52f774d9ced47c4d565751f6607be7f45f45655e864481efd8e05549d685635df154daebe66a694c67 ++
      wordBlock 8 9 0xcdecc983eaf8664be8).toArray

theorem row2953_length : List.length alpha1betaModes.m1066.bad = 249 := by decide +kernel

theorem row2953_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1066).kinds (stencil GateBits.models[3]! 2953).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1066.bad beta1betaModes.m2953.bad row2953_addresses 0 100 = true := by decide +kernel

theorem row2953_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1066).kinds (stencil GateBits.models[3]! 2953).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1066.bad beta1betaModes.m2953.bad row2953_addresses 100 100 = true := by decide +kernel

theorem row2953_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1066).kinds (stencil GateBits.models[3]! 2953).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1066.bad beta1betaModes.m2953.bad row2953_addresses 200 49 = true := by decide +kernel

theorem row2953 : Transfer.Receipt (stencil GateBits.models[1]! 1066) (stencil GateBits.models[3]! 2953)
    alpha1betaModes.m1066.bad beta1betaModes.m2953.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩,row2953_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row2953_window0 row2953_window1) row2953_window2)
  rw [row2953_length]
  exact h

end Seven.GateSheet.beta1betaTransfers72
