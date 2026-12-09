module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers111

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3267_addresses : Array Nat := (wordBlock 9 60 0x7abd9f0f7783b5dcef78bc9e8f37cbedf4e57239dcce874badd8ea6bb61b4d96eb71b6df6f381acd570b8dc4cb64b2194cc67335a0cf68b1d8cd36a34980c161b0988c5 ++
      wordBlock 9 60 0x33998b25b2b15cb05a2e174bc5f3012c9850291349c4f2894ca8551c8e8783b1e8f8803f209088843229188e482492a0b0683c22130a85c321afd7e3f9ff0080c0a0704 ++
      wordBlock 9 60 0x4ba6134994e26d26944aa753c9f48a351c8f482490e8a44225168c40a09068442a18f47b3e9f0fc803f9cce8753b1e0ee79351acdc71361b4e06f341a4e4643098cc465 ++
      wordBlock 9 60 0x904c28180b05c2a100d864340c0682c1e0e038200c0a048000202018100ab35a2d56cb75c2e574bb5e2f57cbf53a9950a9552b156ad572bd60b258a8146a2522854a96 ++
      wordBlock 9 30 0x5c2d178c06235190cc68361c0dc4e281488444261288c482a158b03a1e0e07c4011).toArray

theorem row3267_length : List.length beta1betaModes.m3241.bad = 270 := by decide +kernel

theorem row3267_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3241).kinds (stencil GateBits.models[3]! 3267).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3241.bad beta1betaModes.m3267.bad row3267_addresses 0 100 = true := by decide +kernel

theorem row3267_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3241).kinds (stencil GateBits.models[3]! 3267).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3241.bad beta1betaModes.m3267.bad row3267_addresses 100 100 = true := by decide +kernel

theorem row3267_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3241).kinds (stencil GateBits.models[3]! 3267).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3241.bad beta1betaModes.m3267.bad row3267_addresses 200 70 = true := by decide +kernel

theorem row3267 : Transfer.Receipt (stencil GateBits.models[3]! 3241) (stencil GateBits.models[3]! 3267)
    beta1betaModes.m3241.bad beta1betaModes.m3267.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩,row3267_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row3267_window0 row3267_window1) row3267_window2)
  rw [row3267_length]
  exact h

end Seven.GateSheet.beta1betaTransfers111
