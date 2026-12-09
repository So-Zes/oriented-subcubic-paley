module

public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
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

namespace Seven.GateSheet.beta1betaTransfers3

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row196 : Transfer.Receipt (stencil GateBits.models[10]! 1605) (stencil GateBits.models[3]! 196)
    (alpha1betaModes.m1605.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1605).kinds)) beta1betaModes.m196.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩,(wordBlock 7 60 0x244d8244d151234a50315932a5ad5f1a4474ea149833018960e68b8a16ca608543049e3e0008e1ecda356cddc3974ec69b574a9d1 ++
      wordBlock 7 24 0x2081ebe7e7163c9f40103081614388757419a86711).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row200 : Transfer.Receipt (stencil GateBits.models[10]! 1555) (stencil GateBits.models[3]! 200)
    (alpha1betaModes.m1555.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1555).kinds)) beta1betaModes.m200.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,1,3,5],[0,3,2,4,1,5]⟩,(wordBlock 4 9 0x345678021).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row202_addresses : Array Nat := (wordBlock 9 60 0x6fb8da2e67535000260194c6902380c46ad904a5deaa55a2894cdd31c81946232380fc7f87c40783d92c981e10954ad50e2548e5c83a33ba0d12f9bcc26b319b4ca6734 ++
      wordBlock 9 60 0x408cd85048ca190e8844a29168546c191c9b47a8162087a44920c482b160e9149231329f509dda10c5533e16a714ad970b55bbde3adc72af9cebf7626996ce663363f0a ++
      wordBlock 9 60 0x2090886442291880482b924d8f0608122f2736bc4944b79130b64d23950b45d57978eaa47b424be663e3f4f0fa32954e27481bcce4736c384f2e9759f49cc080158b880 ++
      wordBlock 9 60 0x2948b2078da8e100c3b0502a160b86032130dab2286a00bfa58ad8a8722c1d0f0a83e20170684e2d18211611a4c2798e3630ae5f31e1baf6483b5d484702134bb4502f ++
      wordBlock 9 60 0x5e2ee472288aaddc226aa09289c89ac9b6c93d9e9f8fb08808462b80ab92a0b303e01a12120b25a6b7f941ad2e37b5d66d36943a1aef288ca3006418292c9d630384a3f ++
      wordBlock 9 12 0x1f13cb06e9430e38936d4a590de).toArray

theorem row202_length : List.length (alpha1betaModes.m1579.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1579).kinds)) = 312 := by decide +kernel

theorem row202_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 1579).kinds (stencil GateBits.models[3]! 202).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1579.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1579).kinds)) beta1betaModes.m202.bad row202_addresses 0 100 = true := by decide +kernel

theorem row202_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 1579).kinds (stencil GateBits.models[3]! 202).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1579.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1579).kinds)) beta1betaModes.m202.bad row202_addresses 100 100 = true := by decide +kernel

theorem row202_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 1579).kinds (stencil GateBits.models[3]! 202).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1579.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1579).kinds)) beta1betaModes.m202.bad row202_addresses 200 87 = true := by decide +kernel

theorem row202_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 1579).kinds (stencil GateBits.models[3]! 202).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1579.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1579).kinds)) beta1betaModes.m202.bad row202_addresses 287 25 = true := by decide +kernel

theorem row202 : Transfer.Receipt (stencil GateBits.models[10]! 1579) (stencil GateBits.models[3]! 202)
    (alpha1betaModes.m1579.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1579).kinds)) beta1betaModes.m202.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩,row202_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join row202_window0 row202_window1) row202_window2) row202_window3)
  rw [row202_length]
  exact h

theorem row204 : Transfer.Receipt (stencil GateBits.models[10]! 1603) (stencil GateBits.models[3]! 204)
    (alpha1betaModes.m1603.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1603).kinds)) beta1betaModes.m204.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩,(wordBlock 5 27 0x329887629cd4426ab6b2ef8c14476758).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row208 : Transfer.Receipt (stencil GateBits.models[10]! 1553) (stencil GateBits.models[3]! 208)
    (alpha1betaModes.m1553.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1553).kinds)) beta1betaModes.m208.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,1,3,5],[0,3,2,4,1,5]⟩,(wordBlock 3 6 0x19aa0).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row210_addresses : Array Nat := (wordBlock 7 60 0xa68c207c551cbdab86e5d74ca70516cf1a42b60bd9197c7c59e004267733266d3bcfc602f96a1a0d4a44f8288e82db04a996bef6d ++
      wordBlock 7 60 0x8082b6a60b8e65799f83fafded4358c79b4041a4f44ede475edf5412c00ccca6c4d12bf137c9b8e7480e5545c52b7075fadd08c1e ++
      wordBlock 7 6 0xd0de29797b).toArray

theorem row210_length : List.length (alpha1betaModes.m1577.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1577).kinds)) = 126 := by decide +kernel

theorem row210_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩ (stencil GateBits.models[10]! 1577).kinds (stencil GateBits.models[3]! 210).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1577.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1577).kinds)) beta1betaModes.m210.bad row210_addresses 0 100 = true := by decide +kernel

theorem row210_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩ (stencil GateBits.models[10]! 1577).kinds (stencil GateBits.models[3]! 210).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1577.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1577).kinds)) beta1betaModes.m210.bad row210_addresses 100 26 = true := by decide +kernel

theorem row210 : Transfer.Receipt (stencil GateBits.models[10]! 1577) (stencil GateBits.models[3]! 210)
    (alpha1betaModes.m1577.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1577).kinds)) beta1betaModes.m210.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩,row210_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row210_window0 row210_window1)
  rw [row210_length]
  exact h

theorem row220 : Transfer.Receipt (stencil GateBits.models[10]! 1587) (stencil GateBits.models[3]! 220)
    (alpha1betaModes.m1587.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1587).kinds)) beta1betaModes.m220.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩,(wordBlock 6 48 0x4546400748294629d30b78d3949832135986995cf41f6e18228dc9e856aa6bb09b6fb84).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row226 : Transfer.Receipt (stencil GateBits.models[10]! 1561) (stencil GateBits.models[3]! 226)
    (alpha1betaModes.m1561.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1561).kinds)) beta1betaModes.m226.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,1,3,5],[0,3,2,4,1,5]⟩,(wordBlock 4 9 0x23451786).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row228 : Transfer.Receipt (stencil GateBits.models[10]! 1585) (stencil GateBits.models[3]! 228)
    (alpha1betaModes.m1585.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1585).kinds)) beta1betaModes.m228.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩,(wordBlock 7 60 0x74e62456cee8102b5e311a2584df0a2b347481b00ba60ee581dc26c8a872ace9f5a91dc7ae48fc592edecb878eae4139ecdfdbaf7 ++
      wordBlock 7 60 0x78c84692ef5b93b694d8024693674f29f2d98310a8021eccb54a4c2c048158dd168cbf80e17b05d0613168d59ed3c8a194dc7d1f4).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers3
