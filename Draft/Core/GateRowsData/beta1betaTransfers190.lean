module

public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers190

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5352_addresses : Array Nat := (wordBlock 8 60 0x5f6260616364654e4f53505152545542434749444546484a4b4c4d3c3d3e3f4041adaeafb0a9aaabaca6a7a8a5a4a3a2a09fa19c9d9e969798999a9b ++
      wordBlock 8 60 0x507029091929394958a8b8e8f8d8c898883828584868781807f7e6a6b6c6d6e6f707271737475767778797a7b7c7d66686769565758595a5b5c5d5e ++
      wordBlock 8 57 0x36373b383a3928292a2b2c2d2e2f3335303134321f20211e23222524272615141716191a1c1b1d1809080b0a0d0c0f10110e13120100030406).toArray

theorem row5352_length : List.length beta1betaModes.m1140.bad = 177 := by decide +kernel

theorem row5352_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1140).kinds (stencil GateBits.models[3]! 5352).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1140.bad beta1betaModes.m5352.bad row5352_addresses 0 100 = true := by decide +kernel

theorem row5352_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1140).kinds (stencil GateBits.models[3]! 5352).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1140.bad beta1betaModes.m5352.bad row5352_addresses 100 77 = true := by decide +kernel

theorem row5352 : Transfer.Receipt (stencil GateBits.models[3]! 1140) (stencil GateBits.models[3]! 5352)
    beta1betaModes.m1140.bad beta1betaModes.m5352.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row5352_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row5352_window0 row5352_window1)
  rw [row5352_length]
  exact h

end Seven.GateSheet.beta1betaTransfers190
