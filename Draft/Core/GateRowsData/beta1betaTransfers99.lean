module

public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers99

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3171_addresses : Array Nat := (wordBlock 9 60 0x84c2a170c78bc9e6f47abd9dcf077bedf8fd7f3fe00f77c3e5f4de6fb85c0e271b6db8dd74ba1d4ec75bb5c8e57339d98cd6732594cb67b41a2d269b51aad66bb61b2da ++
      wordBlock 9 60 0x9bce2733a9dcf27b3e9fd028342a1c924b2693ca2532a99cae592d974be61319944625138a4562f168c466432291c6a371c8ec7a3f2083c1a030281c120b0d8743e2108 ++
      wordBlock 9 60 0x3298cc867331a0d26a2f1389e5028948a64a259309a4623920923f201048a4221910783b1f0f468351b0e0723a1b8b85e2d180c46433120944c27140a4542b164d26b36 ++
      wordBlock 9 60 0x542713a9e4fa81428643a09068442a351c8f4824510894522d1870389c8e674359b0da6e379d8ee793c1e8f67c3e9f8fe81401d4aa562b960b25a2d970ba543017cc262 ++
      wordBlock 9 60 0x4018120a0583000010100c08055cae976bc5eaf97ec060b0986c462b198ec854aa956ac56ab96eb857ac162b259ad16ab64c265369a4924d28954b25d44a3522954ca7 ++
      wordBlock 9 24 0x10888461e0f8802e180c86c381d0d0502a16078341c10088482607).toArray

theorem row3171_length : List.length beta1betaModes.m1065.bad = 324 := by decide +kernel

theorem row3171_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1065).kinds (stencil GateBits.models[3]! 3171).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1065.bad beta1betaModes.m3171.bad row3171_addresses 0 100 = true := by decide +kernel

theorem row3171_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1065).kinds (stencil GateBits.models[3]! 3171).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1065.bad beta1betaModes.m3171.bad row3171_addresses 100 100 = true := by decide +kernel

theorem row3171_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1065).kinds (stencil GateBits.models[3]! 3171).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1065.bad beta1betaModes.m3171.bad row3171_addresses 200 87 = true := by decide +kernel

theorem row3171_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩ (stencil GateBits.models[3]! 1065).kinds (stencil GateBits.models[3]! 3171).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1065.bad beta1betaModes.m3171.bad row3171_addresses 287 37 = true := by decide +kernel

theorem row3171 : Transfer.Receipt (stencil GateBits.models[3]! 1065) (stencil GateBits.models[3]! 3171)
    beta1betaModes.m1065.bad beta1betaModes.m3171.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,3,6,5,4],[1,0,2,3,6,5,4]⟩,row3171_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join row3171_window0 row3171_window1) row3171_window2) row3171_window3)
  rw [row3171_length]
  exact h

end Seven.GateSheet.beta1betaTransfers99
