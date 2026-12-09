module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers4

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row260 : Transfer.Receipt (stencil GateBits.models[10]! 385) (stencil GateBits.models[3]! 260)
    (alpha1betaModes.m385.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 385).kinds)) beta1betaModes.m260.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,3,1,5],[0,4,2,3,1,5]⟩,(wordBlock 3 6 0x2c4c8).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row266 : Transfer.Receipt (stencil GateBits.models[10]! 359) (stencil GateBits.models[3]! 266)
    (alpha1betaModes.m359.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 359).kinds)) beta1betaModes.m266.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,3,1,5],[0,4,2,3,1,5]⟩,(wordBlock 5 21 0x41c313092f92c8c9c0746a9c5).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row268 : Transfer.Receipt (stencil GateBits.models[10]! 383) (stencil GateBits.models[3]! 268)
    (alpha1betaModes.m383.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 383).kinds)) beta1betaModes.m268.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,3,1,5],[0,4,2,3,1,5]⟩,(wordBlock 2 3 0x21).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row278 : Transfer.Receipt (stencil GateBits.models[10]! 393) (stencil GateBits.models[3]! 278)
    (alpha1betaModes.m393.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 393).kinds)) beta1betaModes.m278.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,1,3,2,5],[0,2,4,3,1,5]⟩,(wordBlock 7 60 0x48c482b4e0114276a51b32c945975899e3632540848e3630e1809a053a61835807deb764e0d41406c50f7e4df11240c4440f0c314 ++
      wordBlock 7 12 0x38b5ca842262ae74bcf2a).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row283 : Transfer.Receipt (stencil GateBits.models[10]! 364) (stencil GateBits.models[3]! 283)
    (alpha1betaModes.m364.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 364).kinds)) beta1betaModes.m283.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩,(wordBlock 5 18 0x20131ed438b01c54732c89).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row284_addresses : Array Nat := (wordBlock 8 60 0x7c7d7e7b7f808183ac40414243b426949597963e8547484435931c1d4546228d8e908f492c2d2352bb4b4c4d4a4e4f98505130313233bc532e2b3958 ++
      wordBlock 8 60 0x9cadb57254618a191a62636665286c6869a16a676b6d6e916f5d5e5f60a28770716429a8a9abaa595a5b777889797a733a3b3ca41f207475762582b3 ++
      wordBlock 8 60 0x3040608090d0a0c00010b050e07029237572a55998b8cba36a3a5383456a0a6b1a7b99a3d9bb284279dae18b621889e1bafb75c24861e9fb0b83f2f ++
      wordBlock 8 9 0x151217160f11101413).toArray

theorem row284_length : List.length (alpha1betaModes.m367.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 367).kinds)) = 189 := by decide +kernel

theorem row284_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 367).kinds (stencil GateBits.models[3]! 284).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m367.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 367).kinds)) beta1betaModes.m284.bad row284_addresses 0 100 = true := by decide +kernel

theorem row284_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 367).kinds (stencil GateBits.models[3]! 284).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m367.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 367).kinds)) beta1betaModes.m284.bad row284_addresses 100 89 = true := by decide +kernel

theorem row284 : Transfer.Receipt (stencil GateBits.models[10]! 367) (stencil GateBits.models[3]! 284)
    (alpha1betaModes.m367.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 367).kinds)) beta1betaModes.m284.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩,row284_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row284_window0 row284_window1)
  rw [row284_length]
  exact h

def row286_addresses : Array Nat := (wordBlock 8 60 0x100c577337393a351c41267e7f808182834220217a7b7c7d3091791a1b40492d2f312c1d33254e4f505152533422234a4b4c4d640f5647142a78193f ++
      wordBlock 8 60 0x630e5546135929685f908c929394958a898b4374678e8d8f9796989c9b9d485a8811155b665c5d582b1624606d6e6f707172611e1f696a6b6c653884 ++
      wordBlock 8 39 0xa090b010302040807000605443b45122876173d2e329e620d5436753c5e77183e999a86858727).toArray

theorem row286_length : List.length (alpha1betaModes.m391.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 391).kinds)) = 159 := by decide +kernel

theorem row286_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 391).kinds (stencil GateBits.models[3]! 286).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m391.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 391).kinds)) beta1betaModes.m286.bad row286_addresses 0 100 = true := by decide +kernel

theorem row286_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 391).kinds (stencil GateBits.models[3]! 286).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m391.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 391).kinds)) beta1betaModes.m286.bad row286_addresses 100 59 = true := by decide +kernel

theorem row286 : Transfer.Receipt (stencil GateBits.models[10]! 391) (stencil GateBits.models[3]! 286)
    (alpha1betaModes.m391.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 391).kinds)) beta1betaModes.m286.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩,row286_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row286_window0 row286_window1)
  rw [row286_length]
  exact h

theorem row290 : Transfer.Receipt (stencil GateBits.models[10]! 341) (stencil GateBits.models[3]! 290)
    (alpha1betaModes.m341.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 341).kinds)) beta1betaModes.m290.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,1,3,5],[0,3,2,4,1,5]⟩,(wordBlock 4 9 0x201374658).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row292_addresses : Array Nat := (wordBlock 8 60 0x13636465661415671216299469426a1718196b686c2b2c6d6e2d6f702a2e2f448d7230731c743171467576774778794845347b491f4a857c4b4c7d7a ++
      wordBlock 8 60 0x60614d3f7e354e8c8a8b543936883e3b922362955040413d5758590e1a7f431b845182833a524f80810c5e86382627285324893c5a8e210f1011550d ++
      wordBlock 8 30 0x10405020308090a0b0607205b5c5d253233871d93909156221e8f375f).toArray

theorem row292_length : List.length (alpha1betaModes.m365.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 365).kinds)) = 150 := by decide +kernel

theorem row292_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 365).kinds (stencil GateBits.models[3]! 292).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m365.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 365).kinds)) beta1betaModes.m292.bad row292_addresses 0 100 = true := by decide +kernel

theorem row292_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩ (stencil GateBits.models[10]! 365).kinds (stencil GateBits.models[3]! 292).kinds w (.restore ⟨2,5,3,1⟩ : Transfer.Action))
    (alpha1betaModes.m365.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 365).kinds)) beta1betaModes.m292.bad row292_addresses 100 50 = true := by decide +kernel

theorem row292 : Transfer.Receipt (stencil GateBits.models[10]! 365) (stencil GateBits.models[3]! 292)
    (alpha1betaModes.m365.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 365).kinds)) beta1betaModes.m292.bad := by
  refine ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,5,2,4,1,3,6],[0,4,2,5,3,1,6]⟩,row292_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row292_window0 row292_window1)
  rw [row292_length]
  exact h

end Seven.GateSheet.beta1betaTransfers4
