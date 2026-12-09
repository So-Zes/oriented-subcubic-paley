module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers196

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5400_addresses : Array Nat := (wordBlock 8 60 0x655455464748494a4b4c4d4e4f5051525340414243444536373b38393a3c3d3e3f3031323334358c8b898a8788868584828381807e7f79787d7c7b7a ++
      wordBlock 8 60 0x1c1f1e1110131215161714070609080b0a0d0c0f0e01000304050276777475717072736f6e6c6d6a6b68696667565758595a5b5c5d5e5f6061626364 ++
      wordBlock 8 21 0x2c2d2e2f20212223242526272b28292a19181b1a1d).toArray

theorem row5400_length : List.length beta1betaModes.m1136.bad = 141 := by decide +kernel

theorem row5400_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1136).kinds (stencil GateBits.models[3]! 5400).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1136.bad beta1betaModes.m5400.bad row5400_addresses 0 100 = true := by decide +kernel

theorem row5400_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1136).kinds (stencil GateBits.models[3]! 5400).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1136.bad beta1betaModes.m5400.bad row5400_addresses 100 41 = true := by decide +kernel

theorem row5400 : Transfer.Receipt (stencil GateBits.models[3]! 1136) (stencil GateBits.models[3]! 5400)
    beta1betaModes.m1136.bad beta1betaModes.m5400.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row5400_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row5400_window0 row5400_window1)
  rw [row5400_length]
  exact h

end Seven.GateSheet.beta1betaTransfers196
