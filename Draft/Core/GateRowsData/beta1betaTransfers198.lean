module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers198

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5430_addresses : Array Nat := (wordBlock 10 60 0xadab7ae2b99d2759e6789ea7b9da779f27da0281a0e7f9fa82a1684a1a709c6729ce8da3a8fa4294a4692a4e95a5a97a6287a2289a2a8ba326298e619926599a689a6679ae6a9b66c9be6e ++
      wordBlock 10 60 0xb42d3b56d4b46d2b12c5b0ac3b1ac7b22c9b66dab76deb6edcb5ad7b629fa82a4a8ea1a8aa5a9aa8a9ea9abeaaabaabab2ada669aa6e9ca769eaeabbaf2bdafabfb02c1acab3ac2b1ad2b5 ++
      wordBlock 10 60 0xc5315c5b17c8f24c731ec771fc8322c86eabaeeebb2edbbef0bd2f1bd6f2bcedfb82e1b8ae3b92e6b96e7ba2e9c1305c1b07bdef6be2f9beafbbf2fdbfaffc0301c0b03b2acbb3eceb32cd ++
      wordBlock 10 60 0x368db370c230cc0304c631cc4314c8324ca32f27ca325c9b29cab2bcb32dcbb2fcc334cd732ccf31cdb37ce339ceb3bcfb3fcf33dd0341c6b1bc6319c2708c2b0bc370cc4712c3b13c3f10 ++
      wordBlock 10 60 0x48d21489244952649d134511545917461194691b4711d4791f480e93a0e63ace73a8ec3b4e1388e3394e43c8f33d4f43b8ef3c0f1340d1338cf34cd2350d535cd6360cc334dd378df380d9 ++
      wordBlock 10 60 0x58d645956659d685a56a5ad6c4cd344b12d4a92b4a1294b92f4c1314c93b4f1354d9374e1394e90c42d07421094290d4390f44111448f83e4f73d8fb3e8fc40500411033f4fe3fd0241506 ++
      wordBlock 10 60 0x6358e63d906459264d94655966659a66d9c65d986759e67da0561594fd404f53e505465094351d44515485254a5354b5314e53d5054552551535555655d6d5b95a56d5c5755e57d6158162 ++
      wordBlock 10 60 0x799e5759d5761d7691a569da66a1aa6a5ac6ada3685a26d1b36d5b66e1b76bdb06b5ae6c5b25c5725bd705cd755d1765dd785e9795ed7c5f5835f9845fd80615816098661d886258a62d8c ++
      wordBlock 10 60 0x7b9ed82e0c82a0983a0d8420f84e1484a118120381a0582207709c16fdc0711c3719c5721c7731cb729c9739d4735d3741cf749d16f1bb6e5ba6f9bd769d9779dd76ddc781df791e3785e2 ++
      wordBlock 10 60 0x8c2298aa2f8c6329164691e489264a92e4c8ee3c8f63e8fe409064290e44862178721986e1a85a1587a1d7c1ef7c9f17d5f67d1f37f1fb7e1fe7f5f77e9f980a01801ff7a5ea7a1e77b1eb ++
      wordBlock 10 60 0x3c0601c0a024080501305410044120040000c020140495e589665b9725a9765e97e609525393e4d93a5094652956568ce348d6368de388e63a87e208862288e248962689e288ae2c8ba2d ++
      wordBlock 10 60 0xfc3e1044009c260b82f0a0290ac310c02a0b42c0cc350d0320dc361304d13c4e1445014c52108431144411c461244812c4a0741f0781605c190601c06c1a0942408021088230300b0380d ++
      wordBlock 10 60 0x1a0671ac6a1b46c1bc6e1cc761c8771e4781c4741c0751ec7a2449020c8220480214842248821c8622c8a2348c23c8e1745515057158591605c16c5a188631785f180610e4380ec3a0f03d ++
      wordBlock 10 54 0x248932589725095280a1270982649d2789a26c9f288a3290a52a0a629ca92a8ab2b0ad2b8af2c0b12c8b32d0b52d8b72e0b92e8bb2f0bd2f8bf1fc7e1f47c194641a466).toArray

theorem row5430_length : List.length beta1betaModes.m3324.bad = 834 := by decide +kernel

theorem row5430_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3324).kinds (stencil GateBits.models[3]! 5430).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad row5430_addresses 0 100 = true := by decide +kernel

theorem row5430_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3324).kinds (stencil GateBits.models[3]! 5430).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad row5430_addresses 100 100 = true := by decide +kernel

theorem row5430_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3324).kinds (stencil GateBits.models[3]! 5430).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad row5430_addresses 200 87 = true := by decide +kernel

theorem row5430_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3324).kinds (stencil GateBits.models[3]! 5430).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad row5430_addresses 287 70 = true := by decide +kernel

theorem row5430_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3324).kinds (stencil GateBits.models[3]! 5430).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad row5430_addresses 357 59 = true := by decide +kernel

theorem row5430_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3324).kinds (stencil GateBits.models[3]! 5430).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad row5430_addresses 416 53 = true := by decide +kernel

theorem row5430_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3324).kinds (stencil GateBits.models[3]! 5430).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad row5430_addresses 469 48 = true := by decide +kernel

theorem row5430_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3324).kinds (stencil GateBits.models[3]! 5430).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad row5430_addresses 517 44 = true := by decide +kernel

theorem row5430_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3324).kinds (stencil GateBits.models[3]! 5430).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad row5430_addresses 561 41 = true := by decide +kernel

theorem row5430_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3324).kinds (stencil GateBits.models[3]! 5430).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad row5430_addresses 602 39 = true := by decide +kernel

theorem row5430_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3324).kinds (stencil GateBits.models[3]! 5430).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad row5430_addresses 641 36 = true := by decide +kernel

theorem row5430_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3324).kinds (stencil GateBits.models[3]! 5430).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad row5430_addresses 677 35 = true := by decide +kernel

theorem row5430_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3324).kinds (stencil GateBits.models[3]! 5430).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad row5430_addresses 712 33 = true := by decide +kernel

theorem row5430_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3324).kinds (stencil GateBits.models[3]! 5430).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad row5430_addresses 745 32 = true := by decide +kernel

theorem row5430_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3324).kinds (stencil GateBits.models[3]! 5430).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad row5430_addresses 777 30 = true := by decide +kernel

theorem row5430_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩ (stencil GateBits.models[3]! 3324).kinds (stencil GateBits.models[3]! 5430).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad row5430_addresses 807 27 = true := by decide +kernel

theorem row5430 : Transfer.Receipt (stencil GateBits.models[3]! 3324) (stencil GateBits.models[3]! 5430)
    beta1betaModes.m3324.bad beta1betaModes.m5430.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,6,5,4,3],[1,0,2,6,5,4,3]⟩,row5430_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5430_window0 row5430_window1) row5430_window2) row5430_window3) row5430_window4) row5430_window5) row5430_window6) row5430_window7) row5430_window8) row5430_window9) row5430_window10) row5430_window11) row5430_window12) row5430_window13) row5430_window14) row5430_window15)
  rw [row5430_length]
  exact h

end Seven.GateSheet.beta1betaTransfers198
