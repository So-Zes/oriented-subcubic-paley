module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers5

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row294 : Transfer.Receipt (stencil GateBits.models[10]! 389) (stencil GateBits.models[3]! 294)
    (alpha1betaModes.m389.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 389).kinds)) beta1betaModes.m294.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩,(wordBlock 3 6 0x8a9c).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row302 : Transfer.Receipt (stencil GateBits.models[10]! 375) (stencil GateBits.models[3]! 302)
    (alpha1betaModes.m375.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 375).kinds)) beta1betaModes.m302.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩,(wordBlock 4 12 0x45012a3b6897).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row304 : Transfer.Receipt (stencil GateBits.models[10]! 399) (stencil GateBits.models[3]! 304)
    (alpha1betaModes.m399.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 399).kinds)) beta1betaModes.m304.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩,(wordBlock 6 36 0x10831051a15951db24879c48b2984dd51741138f30d89a8df660).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row308 : Transfer.Receipt (stencil GateBits.models[10]! 349) (stencil GateBits.models[3]! 308)
    (alpha1betaModes.m349.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 349).kinds)) beta1betaModes.m308.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,1,3,5],[0,3,2,4,1,5]⟩,(wordBlock 3 6 0x155c).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row310 : Transfer.Receipt (stencil GateBits.models[10]! 373) (stencil GateBits.models[3]! 310)
    (alpha1betaModes.m373.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 373).kinds)) beta1betaModes.m310.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩,(wordBlock 7 60 0x2674a241860d3c12bd81120347c614b0fa05ab891e80f5f3f62ca1438b10a9698392a74cce3c895250a296a9a376c8ccb89aedd17 ++
      wordBlock 7 18 0x1040c205101c33936a1aa9570459c).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row312 : Transfer.Receipt (stencil GateBits.models[10]! 397) (stencil GateBits.models[3]! 312)
    (alpha1betaModes.m397.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 397).kinds)) beta1betaModes.m312.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩,(wordBlock 4 15 0x239a785601de4bc).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row316 : Transfer.Receipt (stencil GateBits.models[10]! 347) (stencil GateBits.models[3]! 316)
    (alpha1betaModes.m347.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 347).kinds)) beta1betaModes.m316.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,1,3,5],[0,3,2,4,1,5]⟩,(wordBlock 3 6 0x110ec).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row318 : Transfer.Receipt (stencil GateBits.models[10]! 371) (stencil GateBits.models[3]! 318)
    (alpha1betaModes.m371.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 371).kinds)) beta1betaModes.m318.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,3,1,2,5],[0,3,4,2,1,5]⟩,(wordBlock 7 60 0x867d1a41a490bc92a68208eb5aa572143070935740627593888cce3010de2bd2c79d469669d8a16304c85f2a7944cd138f204474c ++
      wordBlock 7 21 0x405f953104c9b58a8b8356d944e2689f42).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row337_addresses : Array Nat := (wordBlock 9 60 0xd56b6836cce446896ecf4db434ab9e55efb8d7c7b69b5db5de155b9f6ba3f7dc04526f61d96ce2f63ba4ab092cc4bf3332e9fdeb177bcde0625a29ce52cd08d3391cae6 ++
      wordBlock 9 60 0x90d4a6131a15fb1b0fa1db73b33995162734b06c62b46b867e91478354e2d6283d525155a4dca5356a5dd5eb579c64ded588c596759674e5f47a5d3de1f783c2e19d5a9 ++
      wordBlock 9 60 0xc63ca218ed863e07a0c864724e875bb5dda88d46e4b19dbbd1f11d9048a477c81412778793b9e9b2bc43b29cf9a7c26b4fea842e5b3cbce2a192faeeae1d0d8e546816b ++
      wordBlock 9 60 0x1c1812e77222850e9815325b4b927b6d586556b35265959310e2d4520d9c75980cf6b99aaf492ff5fb259ed16977eb2d5269adbf0571bb3e9faff80661e0f179d334905 ++
      wordBlock 9 60 0x18b79c2a73d1215e6f3830584b457360fc242b15d1c8f6fb89ba7f160ac388c098950c750fa4194822fb3c68354fa81a6ce3d940a20d5e81092b639841863d4d20ccc67 ++
      wordBlock 9 60 0x5816d66160a899107c0b8605227170bdb21a0da2c9cba2a2ec3a1211214e8140f234aabe181617e204a009c0c7051f590cb119712ac6681b1a4d61d1e5aedc1091d08d5 ++
      wordBlock 9 60 0x2ea58ec3900344649121a78d633491154a070312d707804024164d26148a6ab062f0c89c342741c03232d4e40500ac41ec036a88b46e518458aa85486502aa251794cb7 ++
      wordBlock 9 21 0x3b14224789916a287c401f985368020908c662349a99837).toArray

theorem row337_length : List.length (alpha1betaModes.m1084.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1084).kinds)) = 441 := by decide +kernel

theorem row337_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1084).kinds (stencil GateBits.models[3]! 337).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1084.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1084).kinds)) beta1betaModes.m337.bad row337_addresses 0 100 = true := by decide +kernel

theorem row337_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1084).kinds (stencil GateBits.models[3]! 337).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1084.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1084).kinds)) beta1betaModes.m337.bad row337_addresses 100 100 = true := by decide +kernel

theorem row337_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1084).kinds (stencil GateBits.models[3]! 337).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1084.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1084).kinds)) beta1betaModes.m337.bad row337_addresses 200 87 = true := by decide +kernel

theorem row337_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1084).kinds (stencil GateBits.models[3]! 337).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1084.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1084).kinds)) beta1betaModes.m337.bad row337_addresses 287 70 = true := by decide +kernel

theorem row337_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1084).kinds (stencil GateBits.models[3]! 337).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1084.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1084).kinds)) beta1betaModes.m337.bad row337_addresses 357 59 = true := by decide +kernel

theorem row337_window5 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩ (stencil GateBits.models[10]! 1084).kinds (stencil GateBits.models[3]! 337).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m1084.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1084).kinds)) beta1betaModes.m337.bad row337_addresses 416 25 = true := by decide +kernel

theorem row337 : Transfer.Receipt (stencil GateBits.models[10]! 1084) (stencil GateBits.models[3]! 337)
    (alpha1betaModes.m1084.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 1084).kinds)) beta1betaModes.m337.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,3,1,6,5],[0,4,2,3,1,6,5]⟩,row337_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row337_window0 row337_window1) row337_window2) row337_window3) row337_window4) row337_window5)
  rw [row337_length]
  exact h

end Seven.GateSheet.beta1betaTransfers5
