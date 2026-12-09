module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers120

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3432_addresses : Array Nat := (wordBlock 10 60 0x7edfc7a9e87ade97fe0079de67c1ef7b5ee7b1f67ddfe7f5e4795b4715b5721b373db86e5ba6ddb66edbd6f9bf6f1c270dc4701c1719c7729c9731cd739cb741d1749d3751d575dd8765d6 ++
      wordBlock 10 60 0x8da378ee0882605812038721d86e1187a1f806068922582a0780a0f8421484a1584e0e8362288e1986a17862168822189a2782e0c789db771da7c5f37c9f8785dd7d1f578ddf779f97e9e0 ++
      wordBlock 10 60 0x9665896a5b92a519725d97a5f99a649966795e569a66a9a2609866c9ae6f9c2549566398a2f8a22b8b64490e4691e388b2458d6348a62a8f63c926328ba3390a398ea3f9023e906488c231 ++
      wordBlock 10 60 0xaa6b2ac6b0a6eacace94a72b4a769ea92a3aaaad9d6769c6749de78a467da0682a0e72a4a86a1e8aa2e7ca167f9fa8c9ce79a368ea428f9ee7aa0284a2289932529b66e94e4b9364f9424e ++
      wordBlock 10 60 0x20081208831f47c1cc791ec761dc751e07a1d07f1f86a1c0721b46e1b06f1c46b19c66190651a468188631685b1745c1785f18460a4e95a669aa829fa96a7aae98a8aa1a9a97a5aafabaa8 ++
      wordBlock 10 60 0x31cb82f0c82f8b62e4ca2fcc532cc92a4ab2b0b02b4aa2b8af2c4b22cc9e280a1294a227ca3290a629ca825c9824c94254992589a26c9c2748c234882248a2388b23c90244922108521887 ++
      wordBlock 10 60 0x434f53d8f73d105428f93e0fa41cfc3f4fe408db348ce34ce3368e8334cc344d039ce03a4ea33cdd3acd4354d63b0de37ce1388d7360d9370e4394e62e8c1300b4308c32d4bb310bd2dcc6 ++
      wordBlock 10 60 0x4d5364d1104711d46d11449134390f4cd1e48d244852248125499324c5154512b4a917461194591a4a5284b92f4c12d47d384e537405063bcf03c4fb3fcf23cced3b9004210942d034110c ++
      wordBlock 10 60 0x5797d5ed7c5956659d645c97160983611815c16f5f9795dd78619855896158d40559485053a535514ed3c4f93f5553d56945519475295452d4c5254f5414e549575615954d435114249d2c ++
      wordBlock 10 60 0x6699b679876298962d8c671a6695a86a5aa69dab6c9ac6b5ae65995675a0685a267d8e635a468d906459263d9865daf6c1b164d805815b5715d57d685a56d5ad6c5a9735e97f5b9765d175 ++
      wordBlock 10 60 0xcc24094380e43b0d0350d83a0dc2609c2e0bc310a82b0b0300b41605c1a0701b07418064200840c034100481104c0e03c2208c140541e07c0501009020010000b02803008070199462199 ++
      wordBlock 10 33 0x591605615c551504210c3e0fc401104111451140471184c134481244a1384b13c531483d0f0280a432).toArray

theorem row3432_length : List.length beta1betaModes.m1786.bad = 693 := by decide +kernel

theorem row3432_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1786).kinds (stencil GateBits.models[3]! 3432).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1786.bad beta1betaModes.m3432.bad row3432_addresses 0 100 = true := by decide +kernel

theorem row3432_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1786).kinds (stencil GateBits.models[3]! 3432).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1786.bad beta1betaModes.m3432.bad row3432_addresses 100 100 = true := by decide +kernel

theorem row3432_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1786).kinds (stencil GateBits.models[3]! 3432).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1786.bad beta1betaModes.m3432.bad row3432_addresses 200 87 = true := by decide +kernel

theorem row3432_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1786).kinds (stencil GateBits.models[3]! 3432).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1786.bad beta1betaModes.m3432.bad row3432_addresses 287 70 = true := by decide +kernel

theorem row3432_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1786).kinds (stencil GateBits.models[3]! 3432).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1786.bad beta1betaModes.m3432.bad row3432_addresses 357 59 = true := by decide +kernel

theorem row3432_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1786).kinds (stencil GateBits.models[3]! 3432).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1786.bad beta1betaModes.m3432.bad row3432_addresses 416 53 = true := by decide +kernel

theorem row3432_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1786).kinds (stencil GateBits.models[3]! 3432).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1786.bad beta1betaModes.m3432.bad row3432_addresses 469 48 = true := by decide +kernel

theorem row3432_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1786).kinds (stencil GateBits.models[3]! 3432).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1786.bad beta1betaModes.m3432.bad row3432_addresses 517 44 = true := by decide +kernel

theorem row3432_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1786).kinds (stencil GateBits.models[3]! 3432).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1786.bad beta1betaModes.m3432.bad row3432_addresses 561 41 = true := by decide +kernel

theorem row3432_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1786).kinds (stencil GateBits.models[3]! 3432).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1786.bad beta1betaModes.m3432.bad row3432_addresses 602 39 = true := by decide +kernel

theorem row3432_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1786).kinds (stencil GateBits.models[3]! 3432).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1786.bad beta1betaModes.m3432.bad row3432_addresses 641 36 = true := by decide +kernel

theorem row3432_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 1786).kinds (stencil GateBits.models[3]! 3432).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1786.bad beta1betaModes.m3432.bad row3432_addresses 677 16 = true := by decide +kernel

theorem row3432 : Transfer.Receipt (stencil GateBits.models[3]! 1786) (stencil GateBits.models[3]! 3432)
    beta1betaModes.m1786.bad beta1betaModes.m3432.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row3432_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3432_window0 row3432_window1) row3432_window2) row3432_window3) row3432_window4) row3432_window5) row3432_window6) row3432_window7) row3432_window8) row3432_window9) row3432_window10) row3432_window11)
  rw [row3432_length]
  exact h

end Seven.GateSheet.beta1betaTransfers120
