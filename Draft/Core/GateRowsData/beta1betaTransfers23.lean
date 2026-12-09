module

public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers23

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row416_addresses : Array Nat := (wordBlock 7 60 0xb36b8f280fe2c6f3ea243a5467d0efe2141992ee5b8f224ca9b3a9d4ad5ec55dfc36eebb7afe0d7b3163c9874eacd9f465ebdb9f4 ++
      wordBlock 7 60 0x38952203ee1bba72ad6020610294264483c76891be7a3c72e5a000aa142c60d68cdb352a594a84e989070cc17973078eb262204a1 ++
      wordBlock 7 3 0x64d1b).toArray

theorem row416_length : List.length (alpha1betaModes.m1789.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1789).kinds)) = 123 := by decide +kernel

theorem row416_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1789).kinds (stencil GateBits.models[3]! 416).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1789.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1789).kinds)) beta1betaModes.m416.bad row416_addresses 0 100 = true := by decide +kernel

theorem row416_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩ (stencil GateBits.models[10]! 1789).kinds (stencil GateBits.models[3]! 416).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1789.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1789).kinds)) beta1betaModes.m416.bad row416_addresses 100 23 = true := by decide +kernel

theorem row416 : Transfer.Receipt (stencil GateBits.models[10]! 1789) (stencil GateBits.models[3]! 416)
    (alpha1betaModes.m1789.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1789).kinds)) beta1betaModes.m416.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,3,2,1,5,4],[0,3,2,1,5,4]⟩,row416_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row416_window0 row416_window1)
  rw [row416_length]
  exact h

end Seven.GateSheet.beta1betaTransfers23
