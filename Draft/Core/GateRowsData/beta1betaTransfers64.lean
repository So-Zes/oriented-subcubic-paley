module

public import Draft.Core.GateRowsData.WideTransfer3x2730Join
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers64

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2706 : Transfer.Receipt (stencil GateBits.models[3]! 1546) (stencil GateBits.models[3]! 2706)
    beta1betaModes.m1546.bad beta1betaModes.m2706.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 5 21 0x1194e8d73e0c4a16a39801188a4).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row2710_addresses : Array Nat := (wordBlock 8 60 0x848b8286857f887d8183808a7e767778737175727a7079747b7c676d6466686f656a63696e6b6c5e56555a5c52614f5d5f5b58506062535957544e51 ++
      wordBlock 8 60 0x4070c0e0506090d03080a0b020100b1adb3b0b5a8a9b2abacaeafb4b6aaa79ba29a9f9c9da4a0a69ea3a1a5998f90968d9293988e919794958c8789 ++
      wordBlock 8 60 0x47484b413f464c434a4d40493d3235303e3833363c3437393b313a2a2d2b2c2e2f221e261f282021241d231b29271c25171916151a18130f11101412 ++
      wordBlock 8 3 0x444245).toArray

theorem row2710_length : List.length beta1betaModes.m1576.bad = 183 := by decide +kernel

theorem row2710_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1576).kinds (stencil GateBits.models[3]! 2710).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1576.bad beta1betaModes.m2710.bad row2710_addresses 0 100 = true := by decide +kernel

theorem row2710_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 1576).kinds (stencil GateBits.models[3]! 2710).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1576.bad beta1betaModes.m2710.bad row2710_addresses 100 83 = true := by decide +kernel

theorem row2710 : Transfer.Receipt (stencil GateBits.models[3]! 1576) (stencil GateBits.models[3]! 2710)
    beta1betaModes.m1576.bad beta1betaModes.m2710.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,row2710_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row2710_window0 row2710_window1)
  rw [row2710_length]
  exact h

def row2712_addresses : Array Nat := (wordBlock 9 60 0x5b2f98e964ba8d50ab592cd88c95bb29a2984ca7d54ac5a2fd84c35db35aab965b4978cf6b2e998d460a717ad06bab93ca54ea8142a454ab560b15aae180c5633219cd3 ++
      wordBlock 9 60 0x8cc1a11018242e130a8dc52310583c0a1d1589c3e22de6fb81b2e874badd8ef6e399daf971361e6f46d3c1b6dd79391caf1773e9c6f67c3a9c2e77abdd349b512994eaf ++
      wordBlock 9 60 0x9e5569d4fa352e9b509fd628f5cacd6abb31994d2472090c7e6d2a95c8a3d3a96cbe49259849e4d2894cd66f389ccb25d337ec321aff7dbf1fd178d4723b00894420716 ++
      wordBlock 9 60 0xc6e3b2393cae5afd7fc3e231366b0d9edb73bade2dd6faf57ec179b45a6c563bb5def56cb8dcae964b2daad770add02ad57a24f67d41a8d4aa749a1516914aa64eea943 ++
      wordBlock 9 60 0x188c8843c2291c903d18094502b0f8845429160804827118983c220c868361d0e0502a160c05c260e07844241006833158bc7deef984c2e1b2180bee0f1992ca6070597 ++
      wordBlock 9 60 0x39a0906743d19cd86a341a4d64b2a170bc4c2a958ca4d29974945a2d98ca4502c164be5127190cc62301849e571c0b46c411c8cc6e3a1a0d48c3b170bc92401f10c883f ++
      wordBlock 9 48 0x48281606038200a020200c020049251269048a55148b47a311a8e389f4dc7740210da6f3f1fd0c703c1e50e763a9ecf881392211285).toArray

theorem row2712_length : List.length beta1betaModes.m1552.bad = 408 := by decide +kernel

theorem row2712_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 1552).kinds (stencil GateBits.models[3]! 2712).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1552.bad beta1betaModes.m2712.bad row2712_addresses 0 100 = true := by decide +kernel

theorem row2712_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 1552).kinds (stencil GateBits.models[3]! 2712).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1552.bad beta1betaModes.m2712.bad row2712_addresses 100 100 = true := by decide +kernel

theorem row2712_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 1552).kinds (stencil GateBits.models[3]! 2712).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1552.bad beta1betaModes.m2712.bad row2712_addresses 200 87 = true := by decide +kernel

theorem row2712_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 1552).kinds (stencil GateBits.models[3]! 2712).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1552.bad beta1betaModes.m2712.bad row2712_addresses 287 70 = true := by decide +kernel

theorem row2712_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩ (stencil GateBits.models[3]! 1552).kinds (stencil GateBits.models[3]! 2712).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m1552.bad beta1betaModes.m2712.bad row2712_addresses 357 51 = true := by decide +kernel

theorem row2712 : Transfer.Receipt (stencil GateBits.models[3]! 1552) (stencil GateBits.models[3]! 2712)
    beta1betaModes.m1552.bad beta1betaModes.m2712.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,4,2,6,5],[1,0,4,2,3,6,5]⟩,row2712_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row2712_window0 row2712_window1) row2712_window2) row2712_window3) row2712_window4)
  rw [row2712_length]
  exact h

theorem row2718 : Transfer.Receipt (stencil GateBits.models[3]! 1558) (stencil GateBits.models[3]! 2718)
    beta1betaModes.m1558.bad beta1betaModes.m2718.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 6 39 0xa2c92061c51030810239a586291e6dd7e071a5d46555984d238c41134f).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2728 : Transfer.Receipt (stencil GateBits.models[3]! 1568) (stencil GateBits.models[3]! 2728)
    beta1betaModes.m1568.bad beta1betaModes.m2728.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 6 33 0xb2882461c51020c005f75e7205d86996d64935515103cc34e).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2730 : Transfer.Receipt (stencil GateBits.models[3]! 1544) (stencil GateBits.models[3]! 2730)
    beta1betaModes.m1544.bad beta1betaModes.m2730.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 7 60 0x92cd9346cf1eb96ae18b774ed82f54a15ad52b17234c852a43c6cea0389cfa22c64d172450c132a3068b1c4048f22282860610388 ++
      wordBlock 7 15 0x8080951a14380fe0c88afa247).toArray,
    by decide +kernel,by decide +kernel,WideTransfer3x2730.checked⟩

theorem row2736 : Transfer.Receipt (stencil GateBits.models[3]! 1550) (stencil GateBits.models[3]! 2736)
    beta1betaModes.m1550.bad beta1betaModes.m2736.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,5,4],[1,0,3,2,5,4]⟩,(wordBlock 5 24 0x10415b5e53a358e7c22b3a0a64a883).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row2924_addresses : Array Nat := (wordBlock 8 60 0x2d4d2726032c2b2a292824340f0e0d0c3637352533322019051f1e1d1c1b1a023b4c4b3f3e3d3c0142414004565554534849474a182e31302f3a23 ++
      wordBlock 8 60 0x9b82988180975f835e999a7f7e7d7c94935d9695a7a691a59073a4727170abaaa9a86f6e926d6c3817165115504f145239451344432212111046214e ++
      wordBlock 8 60 0xb60abc8c8f8e8d7b6b6a6968075aa359a09f9e9d9c08a2a1b479afae67adac7a666564b3b2b1b0626378606158098b578685840b8a89888774777675 ++
      wordBlock 8 9 0x6b55c5bbbbab9b8b7).toArray

theorem row2924_length : List.length alpha1betaModes.m1125.bad = 189 := by decide +kernel

theorem row2924_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1125).kinds (stencil GateBits.models[3]! 2924).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1125.bad beta1betaModes.m2924.bad row2924_addresses 0 100 = true := by decide +kernel

theorem row2924_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩ (stencil GateBits.models[1]! 1125).kinds (stencil GateBits.models[3]! 2924).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m1125.bad beta1betaModes.m2924.bad row2924_addresses 100 89 = true := by decide +kernel

theorem row2924 : Transfer.Receipt (stencil GateBits.models[1]! 1125) (stencil GateBits.models[3]! 2924)
    alpha1betaModes.m1125.bad beta1betaModes.m2924.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[3,0,1,2,4,5],[1,2,3,0,4,5]⟩,row2924_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row2924_window0 row2924_window1)
  rw [row2924_length]
  exact h

end Seven.GateSheet.beta1betaTransfers64
