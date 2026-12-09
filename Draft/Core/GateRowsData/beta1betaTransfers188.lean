module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers188

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5348_addresses : Array Nat := (wordBlock 10 60 0x6396b5b1755d9595695b5715f5816d5b9735d16f5c1775e1725c55454d6258d645856659d685956a5a5555595855d5d5793f50144515485254651d4b53151549415094d5394f5413e50d4a ++
      wordBlock 10 60 0x701c1709c367da6695af6b9b671dc4715c8719a0685a76a1ab6ddc9729936518762195659816097f6018a6258f6418c62d7a5e5926458460d99669976619c6759e66d7b5f97c5f5866158d ++
      wordBlock 10 60 0x77de3791cd739cf741d2745d7761e2785e6795f17c9d9769db771eb7b1e97a9f07b5ee7bdd6755d3751dd779e77a1b46c9b36edb96e1ba6f1cb731a26a9a96d5ac6b5bd6c5b06f9bf691a3 ++
      wordBlock 10 60 0x8c6328e23d9264691e4892a398ea4b931f87e5ff7e9fb802018420f865f37d1f78160280e0481a1184a1c86e1a8761e7d5fd7f1fe81e0884e1487df682a0982e0c8561685e188820e835e0 ++
      wordBlock 10 60 0x1344e14051148451184a11c481244f10c44104421003f0f43e0e8390f03b0d8370e22589a2b8b23e8fe218a2278a62d8ba358ce348da379024188a2f8c24290e449164d93a2a8ee3c88e24 ++
      wordBlock 10 60 0x25c982649a21c8822c892288c24c94284a226c9c28ca41e47a1dc781d47619c681a86b1b06d1b86f1c0731d0711c8691785d1985c1645a16c5f18063188641946114c541545615c5812c4c ++
      wordBlock 10 60 0x320c7324ca32ccc2f4be308c1338cd310c32bcb02d4b62e4ba2dcb82a8a92c4b22acac2ccb4298a52b8ad2a0a727ca02749e1fc7b1f0801f47e23c902348e2148620c81210822449225496 ++
      wordBlock 10 60 0x474fe3fcef3b8f33c8fa3ed0140103408f13c0f53d0f73d8fd3f0f93e0e7398e93a0ea34cd8384e0388e3368d9344d2354d4374dc36ce5390ed3b0eb35cd637cde33cd0318c52ecbc300bf ++
      wordBlock 10 60 0xc04015334d121491254a1294a92b4d536489234b12d4e5374e12649d2e4bd314c9304e93b4f13d45113421074310d44911441164551e47d20411094390f46117469194190542d0a4711b ++
      wordBlock 10 51 0x340d4320cc300c42709025098280a42a0ac2c0b42e0bc230881a06c1e07c1c07420084150501705819060090200a02c0e03c0c0341004413048070180000402).toArray

theorem row5348_length : List.length beta1betaModes.m1188.bad = 591 := by decide +kernel

theorem row5348_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1188).kinds (stencil GateBits.models[3]! 5348).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1188.bad beta1betaModes.m5348.bad row5348_addresses 0 100 = true := by decide +kernel

theorem row5348_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1188).kinds (stencil GateBits.models[3]! 5348).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1188.bad beta1betaModes.m5348.bad row5348_addresses 100 100 = true := by decide +kernel

theorem row5348_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1188).kinds (stencil GateBits.models[3]! 5348).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1188.bad beta1betaModes.m5348.bad row5348_addresses 200 87 = true := by decide +kernel

theorem row5348_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1188).kinds (stencil GateBits.models[3]! 5348).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1188.bad beta1betaModes.m5348.bad row5348_addresses 287 70 = true := by decide +kernel

theorem row5348_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1188).kinds (stencil GateBits.models[3]! 5348).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1188.bad beta1betaModes.m5348.bad row5348_addresses 357 59 = true := by decide +kernel

theorem row5348_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1188).kinds (stencil GateBits.models[3]! 5348).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1188.bad beta1betaModes.m5348.bad row5348_addresses 416 53 = true := by decide +kernel

theorem row5348_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1188).kinds (stencil GateBits.models[3]! 5348).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1188.bad beta1betaModes.m5348.bad row5348_addresses 469 48 = true := by decide +kernel

theorem row5348_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1188).kinds (stencil GateBits.models[3]! 5348).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1188.bad beta1betaModes.m5348.bad row5348_addresses 517 44 = true := by decide +kernel

theorem row5348_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 1188).kinds (stencil GateBits.models[3]! 5348).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1188.bad beta1betaModes.m5348.bad row5348_addresses 561 30 = true := by decide +kernel

theorem row5348 : Transfer.Receipt (stencil GateBits.models[3]! 1188) (stencil GateBits.models[3]! 5348)
    beta1betaModes.m1188.bad beta1betaModes.m5348.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row5348_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5348_window0 row5348_window1) row5348_window2) row5348_window3) row5348_window4) row5348_window5) row5348_window6) row5348_window7) row5348_window8)
  rw [row5348_length]
  exact h

end Seven.GateSheet.beta1betaTransfers188
