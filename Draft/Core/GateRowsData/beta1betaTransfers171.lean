module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers171

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5118_addresses : Array Nat := (wordBlock 9 60 0x8743446223118cc8657bbe02210229101e0e239183c1f8642c2c178c45c7c3f2713ca453241262d15201046230058285e2e0482048257cbe8542b028103a1c0d8680602 ++
      wordBlock 9 60 0x28941d0e72f17e391b7037c84432a951e8f37fc00ae5606831fafe6f374582d2d969cce5783bcba5c0381a25116e36c30191d8e9c8e38441c7a3c0080026121b0dc7039 ++
      wordBlock 9 60 0x3b9e164b14622cea764522560af773b42a1482c18522880c08643374ba9eaf62512cc2607dbf1c4e1269320903854244e261a0d5d8eb2c166210f8d465e2f28a44c4220 ++
      wordBlock 9 60 0x33ab95aac559c6b26b984be51276b35584c14924580bf65326787040a08fe80334ba5a974c4823ed067ad166ce66a753d2692aed791e8ead56ca35228544c863ceeb542 ++
      wordBlock 9 60 0xb1dbada954b2a95355ab4b256934a369b360afa994b47a454ea8bd5f1d0e75bb62a27d61539cad76a5c2de95496c35ea090ae5a51e6d994c65529914850a8643a20d941 ++
      wordBlock 9 60 0x9d4e649235cae9a4d1a7534f27a9b4d6af585027cd469a652ee16f4220d8cc5a04fe69334da7188c3b459d1a8e9bce28b4665b30de6ea1d96c8994d598f944a79ecd162 ++
      wordBlock 9 9 0x13da9546bd5d3e9f9a8d3).toArray

theorem row5118_length : List.length alpha1betaModes.m1837.bad = 369 := by decide +kernel

theorem row5118_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1837).kinds (stencil GateBits.models[3]! 5118).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1837.bad beta1betaModes.m5118.bad row5118_addresses 0 100 = true := by decide +kernel

theorem row5118_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1837).kinds (stencil GateBits.models[3]! 5118).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1837.bad beta1betaModes.m5118.bad row5118_addresses 100 100 = true := by decide +kernel

theorem row5118_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1837).kinds (stencil GateBits.models[3]! 5118).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1837.bad beta1betaModes.m5118.bad row5118_addresses 200 87 = true := by decide +kernel

theorem row5118_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1837).kinds (stencil GateBits.models[3]! 5118).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1837.bad beta1betaModes.m5118.bad row5118_addresses 287 70 = true := by decide +kernel

theorem row5118_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1837).kinds (stencil GateBits.models[3]! 5118).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1837.bad beta1betaModes.m5118.bad row5118_addresses 357 12 = true := by decide +kernel

theorem row5118 : Transfer.Receipt (stencil GateBits.models[1]! 1837) (stencil GateBits.models[3]! 5118)
    alpha1betaModes.m1837.bad beta1betaModes.m5118.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩,row5118_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5118_window0 row5118_window1) row5118_window2) row5118_window3) row5118_window4)
  rw [row5118_length]
  exact h

end Seven.GateSheet.beta1betaTransfers171
