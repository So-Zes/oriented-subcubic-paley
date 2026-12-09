module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers79

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2972_addresses : Array Nat := (wordBlock 9 60 0x9af2250d12aee230c0dc5877091744175131989046261b45c60cb9147086ed28c6880ca908642d196488022c88f46c211d0e104844410925983f1d3149abe148383032 ++
      wordBlock 9 60 0x620e468f47c07d86f12abdd840f7b305e0357a958245429b5dbace1e93db8cd1e139ac506dc39b4d57ec543c2a6cb503a0700b61a6d1878c40ce07d8005f0a5e9203514 ++
      wordBlock 9 60 0x228ddcaea05815c8bf13919d24771ba1bcf3068299efc024058e2b25c023e147fc1412037f4118c2c254205aec8c0547d0383c0a0cfa9005c10d06f80a16227794818ee ++
      wordBlock 9 60 0x4fdcd41284f4f2ac71b95b8c92d5b4ae4eab924d91d55484ed2354994b9072c9d252b65c9323e6b33ba9ee729c92ce0b323554d2632a713c9c2d27c8e098e775b998028 ++
      wordBlock 9 60 0xb42c0bd8cb3d7ecc7039a1f13303c232bd654de2933444edc69c68a55dd1467a6d269948494f6d89556d1ef08b3351ad78e9ba6952a3a5d15058b49a5971535ccbd6f74 ++
      wordBlock 9 60 0x3cdbf107d42def0f7a402b30980ad5fd4e6cc1df8f47eb6ca502b2579d6d47f351f0b65ab85d91aa4575e4d786c2a94df57c69c9435db21dd0963a05a5625fb0186853f ++
      wordBlock 9 39 0x2893065319892f4334d42833e59d3d1288a8d615086b11d0ec5d2c15d695c305856b52c11bab37d531b7037c).toArray

theorem row2972_length : List.length alpha1betaModes.m1077.bad = 399 := by decide +kernel

theorem row2972_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1077).kinds (stencil GateBits.models[3]! 2972).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1077.bad beta1betaModes.m2972.bad row2972_addresses 0 100 = true := by decide +kernel

theorem row2972_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1077).kinds (stencil GateBits.models[3]! 2972).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1077.bad beta1betaModes.m2972.bad row2972_addresses 100 100 = true := by decide +kernel

theorem row2972_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1077).kinds (stencil GateBits.models[3]! 2972).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1077.bad beta1betaModes.m2972.bad row2972_addresses 200 87 = true := by decide +kernel

theorem row2972_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1077).kinds (stencil GateBits.models[3]! 2972).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1077.bad beta1betaModes.m2972.bad row2972_addresses 287 70 = true := by decide +kernel

theorem row2972_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩ (stencil GateBits.models[1]! 1077).kinds (stencil GateBits.models[3]! 2972).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1077.bad beta1betaModes.m2972.bad row2972_addresses 357 42 = true := by decide +kernel

theorem row2972 : Transfer.Receipt (stencil GateBits.models[1]! 1077) (stencil GateBits.models[3]! 2972)
    alpha1betaModes.m1077.bad beta1betaModes.m2972.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,2,1,4,5],[1,3,2,0,4,5]⟩,row2972_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row2972_window0 row2972_window1) row2972_window2) row2972_window3) row2972_window4)
  rw [row2972_length]
  exact h

end Seven.GateSheet.beta1betaTransfers79
