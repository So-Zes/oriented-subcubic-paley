module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers167

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row4968_addresses : Array Nat := (wordBlock 10 60 0x9365597a668fa4693a569866997e678fe4793e579064998268902489425896a628ea4292a52a2a8ba2289a328da3a8fa5295a4a93a4690a5a97a6299a7a9ca6a9ba769fa86a2a8ea0a92a5 ++
      wordBlock 10 60 0xb16c7b22c6b32cbb26cab36ceb0ac39ba6a9b26d9be6b9ca739d2709d6719da779e2799f67a9f27e9fe7ba0281a0a83a1285a1a8796e638ee4392e53972648f2449325494659976658f645 ++
      wordBlock 10 60 0xb5edfb62e0b66e1b6ae2b92e3b4edbb52dcb56ddb5adebc2efbb6eebcaf1bcef4bd6f6bdeebbb2b8aeab9aeebeafebdaf2c1b02aaacaabaceacad2adad6aeadaafadea7a9aa8ac2a9ac6c4 ++
      wordBlock 10 60 0xc5312c5713c5b17c6319bfafcbf6fbbeaf9be300bff01c1b0ec1f0fc2310c0b0ac0f0bc2711c130cc170dc8720c9323c9726ca327c8b29c6b1bc771ec7f1cb9ae5b9ee9ba2eab42cfb46d2 ++
      wordBlock 10 60 0xdab73daf7ee0b81e1383e037fde375ddb77de77adef7ddf342d0343d0745d132bcab2dcb33ccd33dcd73ecff36cbb37cbf38cc339cc73accb3bccf4ed374cd4b51d434fd1f46d2349d2f4a ++
      wordBlock 10 60 0xe879ae8b9be8f97e7f9ce939de979ee9ba7ea3a9eabaeebfabec3b1eb3adecbb3ed3b5edb53d5b58d5f59d5754d6b5ed735dd6f5fd8362d8763d9374db36ed9b6dd976fd9f70da371da772 ++
      wordBlock 10 60 0x2dcbb2e8b92e0bc2f4bf2f8c3304c2300af2b8681986919c6c1a86d1ac6e1bc721c0731c4741d4761dc791e07b1e87d1f388e2b89e2f85e1f86e3b90e3f91e338de4b93e5395e5b98e8399 ++
      wordBlock 10 60 0x3d0f93e0f63dca0288a128ca629ca9294a8290aa2acad2b07f1f88a2089b24c8b20c9c2508f21c8c2109d2548d2149e258982408e2189f25c8820099244892049a248b22ccb12c0b42d4b6 ++
      wordBlock 10 60 0x3b0f13b8f03c8f33bcc4314c631ce336ccc350e4370cd354c8340e5374ce358e6378cf35ce0360c9344e737ce1364ca348e2368cb34cfa3ecfc3f501400fe3fd0240d05411094210641cf5 ++
      wordBlock 10 60 0x595695a16659d6c5b56a5ad6e5bd705c52148d2048925491274990b4290c4351346d14471154750f45d1f4790e459104611146512469304c5324cd284a52a4ad2f4b12d4b8e83a8e93aced ++
      wordBlock 10 60 0x681a16895f5856357960589344d5374e5364e13b4e93c4f5445315457145535555753f51d4f55d40521505613e51941525515654e55942529525694352d5356d735c9745d5765dd795e164 ++
      wordBlock 10 60 0x6f5b66f9b76fdb8701b9705c270dc4715c671dc8725ca72dcc7359565d946599264d7b5e97c5f57f5f98763d81625826298362d84631806219064585635866399a66d986659c6759e67da3 ++
      wordBlock 10 60 0x7c9f87e5f67de00805e278de4795e97ade87a9e679ddf785da76ddc775de781ec7b5cf745ce741d3755d2751d7765d6761a4695a66a1a76a5aa6adac6b5ae6bdb36edb46f1b06c5b26e9b5 ++
      wordBlock 10 60 0x8de388e62488a2588e2789a288a62a8ae2d8b21083a1284e158521183e1785a188661a86e1c87a1d87e21882098220380a0581e0481a0d8320b829fd7edfc7e9fe7fdf47d5ee7bdf17cdf0 ++
      wordBlock 10 60 0x9c24098290ac2d0b0280a8310c02e0bc340d41f0841e080180641d06c1c0682208c0c0341103c100381504c140481605c01000030080501007018090200b02a2e8be308ca318ce348d636 ++
      wordBlock 10 51 0x56160571645a170541545b1745e17c601846218c64194441144210c4611c4912c4c1344e1404f144481285214c3a0ec370e4360e03d0fc3c0f840104330c825).toArray

theorem row4968_length : List.length beta1betaModes.m3808.bad = 951 := by decide +kernel

theorem row4968_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 0 100 = true := by decide +kernel

theorem row4968_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 100 100 = true := by decide +kernel

theorem row4968_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 200 87 = true := by decide +kernel

theorem row4968_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 287 70 = true := by decide +kernel

theorem row4968_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 357 59 = true := by decide +kernel

theorem row4968_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 416 53 = true := by decide +kernel

theorem row4968_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 469 48 = true := by decide +kernel

theorem row4968_window7 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 517 44 = true := by decide +kernel

theorem row4968_window8 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 561 41 = true := by decide +kernel

theorem row4968_window9 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 602 39 = true := by decide +kernel

theorem row4968_window10 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 641 36 = true := by decide +kernel

theorem row4968_window11 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 677 35 = true := by decide +kernel

theorem row4968_window12 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 712 33 = true := by decide +kernel

theorem row4968_window13 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 745 32 = true := by decide +kernel

theorem row4968_window14 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 777 30 = true := by decide +kernel

theorem row4968_window15 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 807 29 = true := by decide +kernel

theorem row4968_window16 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 836 28 = true := by decide +kernel

theorem row4968_window17 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 864 28 = true := by decide +kernel

theorem row4968_window18 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 892 27 = true := by decide +kernel

theorem row4968_window19 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 919 26 = true := by decide +kernel

theorem row4968_window20 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3808).kinds (stencil GateBits.models[3]! 4968).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad row4968_addresses 945 6 = true := by decide +kernel

theorem row4968 : Transfer.Receipt (stencil GateBits.models[3]! 3808) (stencil GateBits.models[3]! 4968)
    beta1betaModes.m3808.bad beta1betaModes.m4968.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row4968_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row4968_window0 row4968_window1) row4968_window2) row4968_window3) row4968_window4) row4968_window5) row4968_window6) row4968_window7) row4968_window8) row4968_window9) row4968_window10) row4968_window11) row4968_window12) row4968_window13) row4968_window14) row4968_window15) row4968_window16) row4968_window17) row4968_window18) row4968_window19) row4968_window20)
  rw [row4968_length]
  exact h

end Seven.GateSheet.beta1betaTransfers167
