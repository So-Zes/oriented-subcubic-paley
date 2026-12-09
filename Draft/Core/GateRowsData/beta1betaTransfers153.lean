module

public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers153

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row4396_addresses : Array Nat := (wordBlock 7 60 0x2b6a3c64867bfc308cb17edac7bf99c50d9946f112a47e888210e167f6455ac54a6b8983eb9581dc24857b3a6a890c6aed19b1025 ++
      wordBlock 7 60 0x358a27d5d71aefabd68226d4d04d3a196e8b105b9cbe45386edb2504502e06df2edf37c359e00f7e7d4e877c1e3801334600ef5d ++
      wordBlock 7 6 0x30d37999dba).toArray

theorem row4396_length : List.length alpha1betaModes.m1577.bad = 126 := by decide +kernel

theorem row4396_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩ (stencil GateBits.models[1]! 1577).kinds (stencil GateBits.models[3]! 4396).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1577.bad beta1betaModes.m4396.bad row4396_addresses 0 100 = true := by decide +kernel

theorem row4396_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩ (stencil GateBits.models[1]! 1577).kinds (stencil GateBits.models[3]! 4396).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1577.bad beta1betaModes.m4396.bad row4396_addresses 100 26 = true := by decide +kernel

theorem row4396 : Transfer.Receipt (stencil GateBits.models[1]! 1577) (stencil GateBits.models[3]! 4396)
    alpha1betaModes.m1577.bad beta1betaModes.m4396.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,row4396_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row4396_window0 row4396_window1)
  rw [row4396_length]
  exact h

theorem row4406 : Transfer.Receipt (stencil GateBits.models[1]! 1587) (stencil GateBits.models[3]! 4406)
    alpha1betaModes.m1587.bad beta1betaModes.m4406.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 6 48 0x3d58423117901d25ef616b1a65f2ce4e09e592389c6ee9adaeaa6818a7490c121414400d).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4408 : Transfer.Receipt (stencil GateBits.models[1]! 1605) (stencil GateBits.models[3]! 4408)
    alpha1betaModes.m1605.bad beta1betaModes.m4408.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 7 60 0x68e45cd9e4644384e17bf3260dd1a45cd168d1e23c7c404b258cdb316028e25949154592ad3ba6e203860a10182020173b96891a1 ++
      wordBlock 7 24 0x7b3060f1d0680d407d4a84cb491529029933d38eb5).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4412 : Transfer.Receipt (stencil GateBits.models[1]! 1561) (stencil GateBits.models[3]! 4412)
    alpha1betaModes.m1561.bad beta1betaModes.m4412.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 4 9 0x356784120).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row4414_addresses : Array Nat := (wordBlock 9 60 0x4852641309490d48037ac9283c6ca1cfc04333e457038a3d9ea0c6094a6ab05781dd8eb1e8f956aa2a950e8752d165e80b779f40677570194a5d0117c005e00980c262 ++
      wordBlock 9 60 0x7223a5a3a22426110481432170a748c9cce571b8a246b118fdc3291b4a06b007fbcdeeed7537a563780cb070f240c6e2f1387084a2100bc602d110abea692f93c8ca034 ++
      wordBlock 9 60 0x6130196ca6331186a15027d9a26999c09253660957cbd112ed74b956ac548a98cb15a4e7150b978bf680a19e27562d1b0d31d891c0dc07069ac190c3758f2e1cacd4d0d ++
      wordBlock 9 60 0x32ad95064233a05e636fa4d3c9c4da692c95394749ed7388ccb11c25244909046a311689441f0fe7639c16424d7c3ba4a9d514883a4e4547c969290130f697688a50478 ++
      wordBlock 9 60 0x87c40844320c78408604419f8f02045823366a354381b4c9b90a7a18469f66d51878d898421e4b8ce18ae01a5b6d83e2b30988b4581f5ba3c8a69839a1fcf19319d06c9 ++
      wordBlock 9 12 0x642d54eda2bca88efd0295a6e0a).toArray

theorem row4414_length : List.length alpha1betaModes.m1579.bad = 312 := by decide +kernel

theorem row4414_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 1579).kinds (stencil GateBits.models[3]! 4414).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1579.bad beta1betaModes.m4414.bad row4414_addresses 0 100 = true := by decide +kernel

theorem row4414_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 1579).kinds (stencil GateBits.models[3]! 4414).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1579.bad beta1betaModes.m4414.bad row4414_addresses 100 100 = true := by decide +kernel

theorem row4414_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 1579).kinds (stencil GateBits.models[3]! 4414).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1579.bad beta1betaModes.m4414.bad row4414_addresses 200 87 = true := by decide +kernel

theorem row4414_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 1579).kinds (stencil GateBits.models[3]! 4414).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1579.bad beta1betaModes.m4414.bad row4414_addresses 287 25 = true := by decide +kernel

theorem row4414 : Transfer.Receipt (stencil GateBits.models[1]! 1579) (stencil GateBits.models[3]! 4414)
    alpha1betaModes.m1579.bad beta1betaModes.m4414.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩,row4414_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join row4414_window0 row4414_window1) row4414_window2) row4414_window3)
  rw [row4414_length]
  exact h

theorem row4416 : Transfer.Receipt (stencil GateBits.models[1]! 1597) (stencil GateBits.models[3]! 4416)
    alpha1betaModes.m1597.bad beta1betaModes.m4416.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 6 48 0x943040144b0724888b6e7b8e5a175f71ebd15eb4ed512a2935091a99960f8c2320295a86).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4420 : Transfer.Receipt (stencil GateBits.models[1]! 1553) (stencil GateBits.models[3]! 4420)
    alpha1betaModes.m1553.bad beta1betaModes.m4420.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 3 6 0x454b).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4422 : Transfer.Receipt (stencil GateBits.models[1]! 1571) (stencil GateBits.models[3]! 4422)
    alpha1betaModes.m1571.bad beta1betaModes.m4422.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 6 48 0x3569034d58c448c6e2ac7a06a6a45a8454199e0bc9b08b6e3d851f2dc29d7a63825c1940).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row4432_addresses : Array Nat := (wordBlock 8 60 0x7c0b6e6c5a8a06210a5f605b87186d80582f1722471d89643f671a26045d331b4c4a40661925094f085e48491c448f244b8e3e2c23277134024e0100 ++
      wordBlock 8 60 0x5456f1e36467f11816a840e1565106b830d1443411f7d7e0f7a68296369301628428d7675357432738c7978317712725c0c82598b072088137b0350 ++
      wordBlock 8 24 0x2b37863d853c3b4d3a392a3852702e515762565561542d53).toArray

theorem row4432_length : List.length alpha1betaModes.m1581.bad = 144 := by decide +kernel

theorem row4432_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩ (stencil GateBits.models[1]! 1581).kinds (stencil GateBits.models[3]! 4432).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1581.bad beta1betaModes.m4432.bad row4432_addresses 0 100 = true := by decide +kernel

theorem row4432_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩ (stencil GateBits.models[1]! 1581).kinds (stencil GateBits.models[3]! 4432).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1581.bad beta1betaModes.m4432.bad row4432_addresses 100 44 = true := by decide +kernel

theorem row4432 : Transfer.Receipt (stencil GateBits.models[1]! 1581) (stencil GateBits.models[3]! 4432)
    alpha1betaModes.m1581.bad beta1betaModes.m4432.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,row4432_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row4432_window0 row4432_window1)
  rw [row4432_length]
  exact h

end Seven.GateSheet.beta1betaTransfers153
