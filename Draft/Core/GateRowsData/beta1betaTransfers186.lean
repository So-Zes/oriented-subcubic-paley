module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers186

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row5266_addresses : Array Nat := (wordBlock 10 60 0xe5b97e3f8ee338de5791e5390e4b93de778e1f85e1b84e2788df37edf77fe0f82e037ae077bd9b67db76cdaf69dab68dc76fdc36edd376dcb75ddf73d6b5bd735dd7b5fd8361d8b63d9365 ++
      wordBlock 10 60 0x6398d63d9766598669966499464d95ee3b9eebbbefbbfef3bdf0bc3f03c4f07c5eababec3b1ebbacebfadecbb3edbb7ed3b5e6399e7b9ae7f9be739de8ba0e8fa1ea7a7ea3a6e93a5e2f8a ++
      wordBlock 10 60 0x6bdb3711b66f1c0721cc6b9b271db96fdc372dcf6c5b56edb86f9c2729ce6c1b46e9c6745d05c5725cd745dd785d5765e57a5ed7c5f57e60d7f60580609846198561d8862d90625916298c ++
      wordBlock 10 60 0x825f97e9fb8060582e0f7c5f57f5fc80a06832107c9f67fa1484e16855a067da2685a468da6695a76a5a86a9ad6b1ab6719b6759e74dd2755d4769dc76ddd759d875dd9715b76f5c1725cd ++
      wordBlock 10 60 0x8f23e902328d2368ea3890e4291a479164492648799e77a5e87adea7b5ee7b1f07bddf779e0785e4795e278e178621c87a1f8661b8762086a048220e849f47e20082a0381e0d845f37ddff ++
      wordBlock 10 60 0x992689ba769ea729fe83996699be779ee73a1a87a2289a2a8ca428ea468fa2e8da4a938b22d8be2e8c6308862388a258a2248a62789a2b8aa4d92e4c92a5093a4f8f63f906338d6378ee39 ++
      wordBlock 10 60 0xac6a9ad2a6aa2acabab0acaaaadeb5adab9ae2bcaf6baaeebfafa5e97e619826298e5194a5595a5395258966579725d96a5ba028499a6a9c2789f26c9d281a16679ae719e67d9b6759fa82 ++
      wordBlock 10 60 0xb42d4b56d7b66dbb76e1b8edfb5ad8b6adcb7ae2b92e0b96e6ba6eab9ee8baeedbb2eebc2f1bbef2bcea4a8e94a5697a6296a669aa769ea7ea0a6e9ca86a2b0ac0b0ec1acea5a9eabab6af ++
      wordBlock 10 60 0xc8b15c531dc5f1cc5b19c871fc831ec631bc6b01c030fc3b11c4304c1b05c1f0dc3309c230bc0f0ac0af7bd6f6bd2fbbe6fabe2ffbf6febf2c6b1ec4b16c8b26cab2eccb46d2b36ceb4ecf ++
      wordBlock 10 60 0xe03e0534ed3f50d4752d4f54d5b55d5f58d6742d0f45d1347d1b48d274ad334bd3731cc332ccf34cd738ce737cef36ceb41cff3dd033ecf327c9b25c932fcbb2aca32bca72dcb313c4b23 ++
      wordBlock 10 60 0x3811040441144310847118481244c1344b12835074250b4330ec4105c34070240b0320e8400581f064210a42f0dc3d04c1e060200a02e0d83c0482706c230ac310e43f05426068220a830 ++
      wordBlock 10 60 0x158571645816c5c1685e1746217c601844f138761d4781dc801e87c1f87f1e47b1f4681a86c1b8701c864198671a46b1b46f1c463194741cc01000030080701805010090200b0280d0300f ++
      wordBlock 10 60 0x350d534c882108720c862148b2308e2348a224942489124c9523c90208812bcb12acad2a8ac2b8b02ccb227ca128ca525c9926c9d278a0288a4258982689c29ca62a4a8154541405314452 ++
      wordBlock 10 60 0x3e8fc3f90040903414f73e4fb3f4ff4050841d0a424b92e8bc2ecbe2f4b42d4b72e0b6364da360d7370db37ce1378e0374c830ccb334cf2fcc1314c931cc4330ce340c0308c6328d2344d6 ++
      wordBlock 10 60 0x4b124495314852349d294ad2f4b5334c9344d5394dd3a4e1365013f4f13e4ed3d3b0eb3b8f03b4ef3a8f43ccf23d8f53c4e3398e7388e4394e93a10c42d124510d43d0e4411144d04418f8 ++
      wordBlock 10 60 0x5294b5254c5354e54152559585715e5515a56d4f5455355d595755f555605856258d64595665a1675a56a5b56f5b9705ad6c4791f4711d45d15459194611a46d415093048122499284a92e ++
      wordBlock 10 6 0x50d445154651d48).toArray

theorem row5266_length : List.length beta1betaModes.m4806.bad = 966 := by decide +kernel

theorem row5266_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 0 100 = true := by decide +kernel

theorem row5266_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 100 100 = true := by decide +kernel

theorem row5266_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 200 87 = true := by decide +kernel

theorem row5266_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 287 70 = true := by decide +kernel

theorem row5266_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 357 59 = true := by decide +kernel

theorem row5266_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 416 53 = true := by decide +kernel

theorem row5266_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 469 48 = true := by decide +kernel

theorem row5266_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 517 44 = true := by decide +kernel

theorem row5266_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 561 41 = true := by decide +kernel

theorem row5266_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 602 39 = true := by decide +kernel

theorem row5266_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 641 36 = true := by decide +kernel

theorem row5266_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 677 35 = true := by decide +kernel

theorem row5266_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 712 33 = true := by decide +kernel

theorem row5266_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 745 32 = true := by decide +kernel

theorem row5266_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 777 30 = true := by decide +kernel

theorem row5266_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 807 29 = true := by decide +kernel

theorem row5266_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 836 28 = true := by decide +kernel

theorem row5266_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 864 28 = true := by decide +kernel

theorem row5266_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 892 27 = true := by decide +kernel

theorem row5266_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 919 26 = true := by decide +kernel

theorem row5266_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 4806).kinds (stencil GateBits.models[3]! 5266).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad row5266_addresses 945 21 = true := by decide +kernel

theorem row5266 : Transfer.Receipt (stencil GateBits.models[3]! 4806) (stencil GateBits.models[3]! 5266)
    beta1betaModes.m4806.bad beta1betaModes.m5266.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row5266_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row5266_window0 row5266_window1) row5266_window2) row5266_window3) row5266_window4) row5266_window5) row5266_window6) row5266_window7) row5266_window8) row5266_window9) row5266_window10) row5266_window11) row5266_window12) row5266_window13) row5266_window14) row5266_window15) row5266_window16) row5266_window17) row5266_window18) row5266_window19) row5266_window20)
  rw [row5266_length]
  exact h

theorem row5268 : Transfer.Receipt (stencil GateBits.models[3]! 4782) (stencil GateBits.models[3]! 5268)
    beta1betaModes.m4782.bad beta1betaModes.m5268.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,(wordBlock 6 57 0x920b2851071810030a8a669e59238a181e7da6dc75759961349550c34e3d0474db5df8c72cefc2aaecbad).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers186
