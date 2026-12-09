module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers127

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row3674_addresses : Array Nat := (wordBlock 9 60 0x77bb9d2ec75ba828572b30d84c1604a2572c94ca8783e1e970261280c081a0c0582a452372b8dc8e270c86403a29954a8090450e8403010040021148feb95b9e4f5f0f7 ++
      wordBlock 9 60 0x8c46e342023919b2d86bb59a4d56a34c3eb65acd271379acd84e26328c05ef479b45a0cf67335e4f126988c8630f0769f4e0c05c2c15592c6190a85c22122e16931daf0 ++
      wordBlock 9 60 0xe06c34199f4fe612f974b5ecf5a65366531a8d4062322190968b35c2dd8ac4a4d228f4682c1a0704a5d28562c259289c5d1dae97353abd5aa9551c914891e8ec723f19 ++
      wordBlock 9 60 0x6ed48444f6e36db4e87339e4f262492022100783abd5d5e2ee49257e3ee81417fc01fcfda2d1048252c9622733150d62f399dce850361c0de2b148b44196cc894446833 ++
      wordBlock 9 60 0x552a789c3e175fac8441a4122a250e6f399de0704e4734fa8160af6543e1d0d2097cc26064c1c805e6431d8cbf5f2f5bee02d9680e0602811f4f96f562b55911940a451 ++
      wordBlock 9 60 0xb8ab95bd0e8f3f55abc1e0add6db65ad4ea8ddef37a984cdf6f97b4aa52cd65b258d2493d26974791c91f4fc8a44ecb67b4369b0ee76c5e2b1999cd76bb3d8389c10a86 ++
      wordBlock 9 60 0x356bf5dd5ea5daea8e47f4ba7b9dd26937cc4e63f21b8db9f0f6974b60303cee69fd009d4f5a2cea652e9b4e8c45f2f95a246daad37fbf58ac3b5db63b1b60afdd2e772 ++
      wordBlock 9 57 0x193ca7238f7abcf178ca3521a4d178bbeb35b97cc623139ecf9d0ea673361b0f96caea3526f372090370b7ab157bedf9e4f1a0d0f24f585c26c761dceda1d106b).toArray

theorem row3674_length : List.length alpha1betaModes.m1317.bad = 477 := by decide +kernel

theorem row3674_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1317).kinds (stencil GateBits.models[3]! 3674).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1317.bad beta1betaModes.m3674.bad row3674_addresses 0 100 = true := by decide +kernel

theorem row3674_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1317).kinds (stencil GateBits.models[3]! 3674).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1317.bad beta1betaModes.m3674.bad row3674_addresses 100 100 = true := by decide +kernel

theorem row3674_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1317).kinds (stencil GateBits.models[3]! 3674).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1317.bad beta1betaModes.m3674.bad row3674_addresses 200 87 = true := by decide +kernel

theorem row3674_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1317).kinds (stencil GateBits.models[3]! 3674).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1317.bad beta1betaModes.m3674.bad row3674_addresses 287 70 = true := by decide +kernel

theorem row3674_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1317).kinds (stencil GateBits.models[3]! 3674).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1317.bad beta1betaModes.m3674.bad row3674_addresses 357 59 = true := by decide +kernel

theorem row3674_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1317).kinds (stencil GateBits.models[3]! 3674).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1317.bad beta1betaModes.m3674.bad row3674_addresses 416 53 = true := by decide +kernel

theorem row3674_window6 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1317).kinds (stencil GateBits.models[3]! 3674).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1317.bad beta1betaModes.m3674.bad row3674_addresses 469 8 = true := by decide +kernel

theorem row3674 : Transfer.Receipt (stencil GateBits.models[1]! 1317) (stencil GateBits.models[3]! 3674)
    alpha1betaModes.m1317.bad beta1betaModes.m3674.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩,row3674_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row3674_window0 row3674_window1) row3674_window2) row3674_window3) row3674_window4) row3674_window5) row3674_window6)
  rw [row3674_length]
  exact h

end Seven.GateSheet.beta1betaTransfers127
