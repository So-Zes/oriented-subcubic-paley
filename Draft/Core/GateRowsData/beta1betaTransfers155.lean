module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers155

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row4484 : Transfer.Receipt (stencil GateBits.models[3]! 2404) (stencil GateBits.models[3]! 4484)
    beta1betaModes.m2404.bad beta1betaModes.m4484.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 4 15 0xb98a56471203edc).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row4486_addresses : Array Nat := (wordBlock 8 60 0x60a0f1004080d0b070005090e1103020c01cecdc5c3c4c0c1cbccc2c6c7c9c8cabfb6bbb5b2b3bdbeb4b7b8bab9bca8a9aaa5a6b0b1acabaeada7af ++
      wordBlock 8 60 0x4c37473b3f4544483c404d4a424b38504f525139493d412f291b222a301e2632252d21232b1f27242c20312e1c343336351d28121516181314191a17 ++
      wordBlock 8 60 0x81828384898c8886907b696d7275706a6e7376796777667e7d807f7a78656b6f74686c717c5853545c5556605a5d59615e5764635f625b463a3e4e43 ++
      wordBlock 8 27 0x999da4a39e93949596989aa29ba097a19f9c878d8f858a91928e8b).toArray

theorem row4486_length : List.length beta1betaModes.m2380.bad = 207 := by decide +kernel

theorem row4486_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 2380).kinds (stencil GateBits.models[3]! 4486).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2380.bad beta1betaModes.m4486.bad row4486_addresses 0 100 = true := by decide +kernel

theorem row4486_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 2380).kinds (stencil GateBits.models[3]! 4486).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2380.bad beta1betaModes.m4486.bad row4486_addresses 100 100 = true := by decide +kernel

theorem row4486_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 2380).kinds (stencil GateBits.models[3]! 4486).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2380.bad beta1betaModes.m4486.bad row4486_addresses 200 7 = true := by decide +kernel

theorem row4486 : Transfer.Receipt (stencil GateBits.models[3]! 2380) (stencil GateBits.models[3]! 4486)
    beta1betaModes.m2380.bad beta1betaModes.m4486.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,row4486_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join row4486_window0 row4486_window1) row4486_window2)
  rw [row4486_length]
  exact h

theorem row4488 : Transfer.Receipt (stencil GateBits.models[3]! 2356) (stencil GateBits.models[3]! 4488)
    beta1betaModes.m2356.bad beta1betaModes.m4488.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 5 21 0xe52d8d498a740402192939460f).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4492 : Transfer.Receipt (stencil GateBits.models[3]! 2386) (stencil GateBits.models[3]! 4492)
    beta1betaModes.m2386.bad beta1betaModes.m4492.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,(wordBlock 5 27 0x20e62906208359be295b4a6f845cc6ad49).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row4494_addresses : Array Nat := (wordBlock 8 60 0xa8abada9aaaca6a7a4a0a19fa2a3a59e9c96989a979b999d929491958e8f939089868b888d878c8a8082837e857f8481727374757678797a7c777d7b ++
      wordBlock 8 60 0x403c413d343536373839323f3a3b33422e302a2b2531262729282f2d2c1d2021221f181c1b2324191a1e060708090b0e0f10140a16171213150c0d11 ++
      wordBlock 8 54 0x405020301006a6e6f61696b6c6d7062716364656667685f585a5255545657505b5d5e605953515c4e494a4c44474645484b4f4d433e).toArray

theorem row4494_length : List.length beta1betaModes.m2362.bad = 174 := by decide +kernel

theorem row4494_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 2362).kinds (stencil GateBits.models[3]! 4494).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2362.bad beta1betaModes.m4494.bad row4494_addresses 0 100 = true := by decide +kernel

theorem row4494_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 2362).kinds (stencil GateBits.models[3]! 4494).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2362.bad beta1betaModes.m4494.bad row4494_addresses 100 74 = true := by decide +kernel

theorem row4494 : Transfer.Receipt (stencil GateBits.models[3]! 2362) (stencil GateBits.models[3]! 4494)
    beta1betaModes.m2362.bad beta1betaModes.m4494.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩,row4494_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row4494_window0 row4494_window1)
  rw [row4494_length]
  exact h

theorem row4500 : Transfer.Receipt (stencil GateBits.models[3]! 2368) (stencil GateBits.models[3]! 4500)
    beta1betaModes.m2368.bad beta1betaModes.m4500.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 5 27 0x41d17b14b6a4e54188300459d5f15b4e92).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4510 : Transfer.Receipt (stencil GateBits.models[3]! 2378) (stencil GateBits.models[3]! 4510)
    beta1betaModes.m2378.bad beta1betaModes.m4510.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 3 6 0x254c1).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4512 : Transfer.Receipt (stencil GateBits.models[3]! 2354) (stencil GateBits.models[3]! 4512)
    beta1betaModes.m2354.bad beta1betaModes.m4512.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 2 3 0x24).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row4518 : Transfer.Receipt (stencil GateBits.models[3]! 2360) (stencil GateBits.models[3]! 4518)
    beta1betaModes.m2360.bad beta1betaModes.m4518.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 5 18 0x410460c6b9eb3a12a20cc5).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers155
