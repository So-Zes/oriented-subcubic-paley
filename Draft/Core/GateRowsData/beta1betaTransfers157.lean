module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers157

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row4646 : Transfer.Receipt (stencil GateBits.models[3]! 946) (stencil GateBits.models[3]! 4646)
    beta1betaModes.m946.bad beta1betaModes.m4646.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 3 6 0x2c688).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row4648_addresses : Array Nat := (wordBlock 9 60 0x52af980b65bae960b159ac96abb5e2f57eb85caa10e753f9f51076451dcfc7a422191a924a255309d3c20112793e2090a9049a6d389e47205167b4623d22964ba653483 ++
      wordBlock 9 60 0x78bc9ff0475b9d9ad165b4192c36ab5db2ce67b8db4db6f37dccd4623158ec670b9594d872359c0dc6eb31c4d26434d46a7512993ead60aad54c2502a542af562b968a4 ++
      wordBlock 9 60 0x884723b2693cae592f92c4e29168acc255319045e232d87c624332944a5daf583c361302773de110e753ce0b0b80405d10a7cbe9f6fc74be1faf681bb1e906863f9def0 ++
      wordBlock 9 60 0xadd92c171bdda6e579c0596b34ea151e994fa9d169351aad1a9752ab5368337a2522a1549e52aaf3d99cd26b369fd0271399d4eeb53eac50e3f1a8dc7a452e8cc4a4724 ++
      wordBlock 9 60 0x140b42809050442a1707868160d07064300c0d8402c120980c10050380008010300acd6fba5defd68b85e2ff75be5dad573bd606c36bb65b6dd63ae576bd5fbed9ec582 ++
      wordBlock 9 60 0x28948aa5f2f16cb8592b9109849271207c402813494422090c963f2311c9e451c0d476391b0dc66311a0bc60321e0f4742012878421d13898541f17088521c160ac4823 ++
      wordBlock 9 27 0x1d0e672379c0e26434988ca6a359a0c061319b4dc67331b0b0542d158a65d).toArray

theorem row4648_length : List.length beta1betaModes.m922.bad = 387 := by decide +kernel

theorem row4648_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 922).kinds (stencil GateBits.models[3]! 4648).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m922.bad beta1betaModes.m4648.bad row4648_addresses 0 100 = true := by decide +kernel

theorem row4648_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 922).kinds (stencil GateBits.models[3]! 4648).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m922.bad beta1betaModes.m4648.bad row4648_addresses 100 100 = true := by decide +kernel

theorem row4648_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 922).kinds (stencil GateBits.models[3]! 4648).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m922.bad beta1betaModes.m4648.bad row4648_addresses 200 87 = true := by decide +kernel

theorem row4648_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 922).kinds (stencil GateBits.models[3]! 4648).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m922.bad beta1betaModes.m4648.bad row4648_addresses 287 70 = true := by decide +kernel

theorem row4648_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 922).kinds (stencil GateBits.models[3]! 4648).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m922.bad beta1betaModes.m4648.bad row4648_addresses 357 30 = true := by decide +kernel

theorem row4648 : Transfer.Receipt (stencil GateBits.models[3]! 922) (stencil GateBits.models[3]! 4648)
    beta1betaModes.m922.bad beta1betaModes.m4648.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,row4648_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row4648_window0 row4648_window1) row4648_window2) row4648_window3) row4648_window4)
  rw [row4648_length]
  exact h

theorem row4650 : Transfer.Receipt (stencil GateBits.models[3]! 898) (stencil GateBits.models[3]! 4650)
    beta1betaModes.m898.bad beta1betaModes.m4650.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 7 60 0x16284090e1828308041007f020c2871a2c788f5bb670e9e3976f9ab262cda2b58b942954c17ad4a91327468511e3e80e9c3668c98 ++
      wordBlock 7 12 0x244ca152c5c8111e3470c).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4654 : Transfer.Receipt (stencil GateBits.models[3]! 928) (stencil GateBits.models[3]! 4654)
    beta1betaModes.m928.bad beta1betaModes.m4654.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,(wordBlock 7 60 0xbd4eadbb152bd9b55a7d2a13a8c78b325488d365c97afe1c17cf224280a95ac52b572f60e512348852a6769d43266d18b56cddd38 ++
      wordBlock 7 42 0x1010080f9e3a70d9a3260b96244ca1522386901e2848c162038608141e3cb930e2c176e5f).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row4656_addresses : Array Nat := (wordBlock 8 60 0x877c7d64606b675d5f5e6869717262636166656e6d6f7074736a6c505c3c52535455565758595a5b4748494a4b4c4d4e4f513d3e3f40414243444546 ++
      wordBlock 8 60 0xb5b4b6b7b9b8bebabbbc999a9c9ea0a2a39293909194958ea4a58f989697a1a6a7a8a99f9b8d9d807e758988777681827f8483868579787a7b8a8c8b ++
      wordBlock 8 60 0xf7f1f8f9fafbdff4f6ecede0e6f2f3e1f0d8d9c5c6c7c8dbcccdced1d6d7c4c9cacbded2d3d4d5c2dcc3cfd0dddabfbdacabb1aeaac1c0b0adafb2b3 ++
      wordBlock 8 60 0x2f30312c2528292b2a26271d1e1f212023221b1c241a14151716181912130b0d0c0f0e11100a01020607090803040500e2e3e4e5e7e8efe9eaebeef5 ++
      wordBlock 8 12 0x393a3b363738333435322d2e).toArray

theorem row4656_length : List.length beta1betaModes.m904.bad = 252 := by decide +kernel

theorem row4656_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 904).kinds (stencil GateBits.models[3]! 4656).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m904.bad beta1betaModes.m4656.bad row4656_addresses 0 100 = true := by decide +kernel

theorem row4656_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 904).kinds (stencil GateBits.models[3]! 4656).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m904.bad beta1betaModes.m4656.bad row4656_addresses 100 100 = true := by decide +kernel

theorem row4656_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 904).kinds (stencil GateBits.models[3]! 4656).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m904.bad beta1betaModes.m4656.bad row4656_addresses 200 52 = true := by decide +kernel

theorem row4656 : Transfer.Receipt (stencil GateBits.models[3]! 904) (stencil GateBits.models[3]! 4656)
    beta1betaModes.m904.bad beta1betaModes.m4656.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩,row4656_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row4656_window0 row4656_window1) row4656_window2)
  rw [row4656_length]
  exact h

theorem row4662 : Transfer.Receipt (stencil GateBits.models[3]! 910) (stencil GateBits.models[3]! 4662)
    beta1betaModes.m910.bad beta1betaModes.m4662.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 5 27 0x20e5310430833ab5f11a4ab382daf73149).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4672 : Transfer.Receipt (stencil GateBits.models[3]! 920) (stencil GateBits.models[3]! 4672)
    beta1betaModes.m920.bad beta1betaModes.m4672.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 7 60 0x3660c972c50a9226308061c1c888142c6891f62f59b55efdbbb727d0a34a756a756a4c9b121cb8b1a3ca93220c27f01dbd7ce5e3a ++
      wordBlock 7 36 0x8141820201bb86cd5a3364c582f5cb502446b109f44a13a53c995aa5270e9a).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4674 : Transfer.Receipt (stencil GateBits.models[3]! 896) (stencil GateBits.models[3]! 4674)
    beta1betaModes.m896.bad beta1betaModes.m4674.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 7 60 0x204c38b1018509181000104141d6ab62cd7a146a52a73e6ce992a5c98916347910e0c280f9fbd70f1bbb6ce5d3360b9ab464c57ad ++
      wordBlock 7 30 0x13ac50a552b448d2254c84e1a3680f1f3a64c142a5cb0e223c692).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4680 : Transfer.Receipt (stencil GateBits.models[3]! 902) (stencil GateBits.models[3]! 4680)
    beta1betaModes.m902.bad beta1betaModes.m4680.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 4 12 0x876452301ba9).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers157
