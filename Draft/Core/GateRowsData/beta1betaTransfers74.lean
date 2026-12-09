module

public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers74

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row2955_addresses : Array Nat := (wordBlock 9 60 0x34182721c2ac36761e2bcc09d380d8f9c65b35c70d467328e60c0da097e3a2b17c225e15331920a0c11c5055261e3ec972aa00e08a362c8ba1c4f928ec1ef725381bede ++
      wordBlock 9 60 0x8d00e6932a28c87f109f084b52794d1a19330c1a625431214a6f3a7e02212167a00a3c069e87e32019e081d60a95919c2008505e584774950ac532c0d1f4331b8d5d45c ++
      wordBlock 9 60 0x21bba22443090204501e90882ed78b99c85d8c45a37042f3c1e5209245e2a2c7c3da502d91bb0172e24b880afd04c2c32f50244e5b441d1221f350818e07078f81e7e22 ++
      wordBlock 9 60 0xc2ec53678c023d0c97b8b35a0bccb37543ac53b050b8f502ef46c04b5b59e1380d0828510d488620e090445025779883b21988a4602613bfa00f37c931d0e772cd89aff ++
      wordBlock 9 60 0xba365b0a938e754ba6d2ac15ea853354e177c964502806b351b86fb7dc2b47fb05d9147aac9f98c6ed932ed16948a498acc36e57294e5954738b63e5356381481b357aa ++
      wordBlock 9 60 0x55e655967b2df50e74af572eb7cb55b9a55fb223b30bfc72d2bb63bca34f75bb0a2f2ebebde35676246521a6ceab1cd84c9bc6d52aca646b58ed7c59c9a2dabd67d08db ++
      wordBlock 9 60 0xda278f384a4b12e488c32736d6b4161d3b58abe897a76a7d2ea19ad0e4f20a3aaaeb5e9ad4a529954cf2e4fb4aa3a92a6b7d726741a849d4970ad55598eaa2cdecd5cb5 ++
      wordBlock 9 21 0x183b9a27109fb620eff8cc56e13077c15fb61b7d3e918789).toArray

theorem row2955_length : List.length alpha1betaModes.m1084.bad = 441 := by decide +kernel

theorem row2955_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1084).kinds (stencil GateBits.models[3]! 2955).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1084.bad beta1betaModes.m2955.bad row2955_addresses 0 100 = true := by decide +kernel

theorem row2955_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1084).kinds (stencil GateBits.models[3]! 2955).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1084.bad beta1betaModes.m2955.bad row2955_addresses 100 100 = true := by decide +kernel

theorem row2955_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1084).kinds (stencil GateBits.models[3]! 2955).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1084.bad beta1betaModes.m2955.bad row2955_addresses 200 87 = true := by decide +kernel

theorem row2955_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1084).kinds (stencil GateBits.models[3]! 2955).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1084.bad beta1betaModes.m2955.bad row2955_addresses 287 70 = true := by decide +kernel

theorem row2955_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1084).kinds (stencil GateBits.models[3]! 2955).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1084.bad beta1betaModes.m2955.bad row2955_addresses 357 59 = true := by decide +kernel

theorem row2955_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩ (stencil GateBits.models[1]! 1084).kinds (stencil GateBits.models[3]! 2955).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1084.bad beta1betaModes.m2955.bad row2955_addresses 416 25 = true := by decide +kernel

theorem row2955 : Transfer.Receipt (stencil GateBits.models[1]! 1084) (stencil GateBits.models[3]! 2955)
    alpha1betaModes.m1084.bad beta1betaModes.m2955.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5,6],[1,3,4,2,0,5,6]⟩,row2955_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row2955_window0 row2955_window1) row2955_window2) row2955_window3) row2955_window4) row2955_window5)
  rw [row2955_length]
  exact h

end Seven.GateSheet.beta1betaTransfers74
