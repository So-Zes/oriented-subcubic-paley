module

public import Draft.Core.GateRowsData.beta1betaModesPart0
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers158

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def row4700_addresses : Array Nat := (wordBlock 8 60 0x9e9f9d93979aa094989b909186878b8c8e888a898d8f807b7a7c8184777d8285787e797f8376676c6f7468696a6d72717075666b6e73636461656062 ++
      wordBlock 8 60 0x251d231c1e211f2416181a13191b14121517090d060711080c0e0f0a0b10aeafb5b6b8b9b0b1b3b4b2b7a4a8aaa9abaca3a2a6a5ada7a195999c9692 ++
      wordBlock 8 60 0x5e5f5d5c5b5a5156574c4d52584e4f535054555941424b4347443e3f45484046494a3834393b35363c373a3d292a2f2c30312d3226272e33282b2022 ++
      wordBlock 8 6 0x50403020100).toArray

theorem row4700_length : List.length beta1betaModes.m3132.bad = 186 := by decide +kernel

theorem row4700_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3132).kinds (stencil GateBits.models[3]! 4700).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3132.bad beta1betaModes.m4700.bad row4700_addresses 0 100 = true := by decide +kernel

theorem row4700_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩ (stencil GateBits.models[3]! 3132).kinds (stencil GateBits.models[3]! 4700).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3132.bad beta1betaModes.m4700.bad row4700_addresses 100 86 = true := by decide +kernel

theorem row4700 : Transfer.Receipt (stencil GateBits.models[3]! 3132) (stencil GateBits.models[3]! 4700)
    beta1betaModes.m3132.bad beta1betaModes.m4700.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,row4700_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row4700_window0 row4700_window1)
  rw [row4700_length]
  exact h

def row4702_addresses : Array Nat := (wordBlock 9 60 0xa3d329b4aa5d06692e984b66b3a98cda5f32964ee793d9fd027d339c4e66f1a8e4823d288c45e43198dc76452693c7e532a95c8e49258843e29138642e2d15874362511 ++
      wordBlock 9 60 0xc3e23177cbee030382c1db6dd73bcdd2eb72b7dc2e377bc5dad16cb4daad75baa572b35daad8ab15aa9d5abd57b3d9ac761b0596c95fa7d3a8551a4d228b46a1d12a550 ++
      wordBlock 9 60 0x3ca250084429c4e46b361bce06d37194cc693519cd06332170b6623097cc05d2f164b4572c1148c4724124944b26134a25229950aa562713ca189bf5ff098abd5ef0b86 ++
      wordBlock 9 60 0x60b016cbc62a713a9e5226132a653a6940ab5628d369f50aa144a556aa55caa482452c934a25524974522d1e8c46a38ec7843a20fa7b3d1fcf87439a09027e3a9dd0686 ++
      wordBlock 9 60 0x76bc1e8f5793cdcae071385c8e77338dd0e96c369b2dc6db79a8d36b355bed76eb259cc663b419ed268b2196ca66b3166b75c2ed5eba582c57ac25a31186b25aae57cbf ++
      wordBlock 9 60 0x1007c36120c04c2c150a05c1a1007838321a088703a1e05830120a010140004018040c07044160d0380c0a090884c2a0ef77d3edf8f97c3fdfd007ebd9d6f1753b9deec ++
      wordBlock 9 36 0x1c8e87a3b1e104663e1a0dc6a361c0fc8042219104e28160a4542b168b84230188bc4426118904a32).toArray

theorem row4702_length : List.length beta1betaModes.m3108.bad = 396 := by decide +kernel

theorem row4702_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3108).kinds (stencil GateBits.models[3]! 4702).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3108.bad beta1betaModes.m4702.bad row4702_addresses 0 100 = true := by decide +kernel

theorem row4702_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3108).kinds (stencil GateBits.models[3]! 4702).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3108.bad beta1betaModes.m4702.bad row4702_addresses 100 100 = true := by decide +kernel

theorem row4702_window2 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3108).kinds (stencil GateBits.models[3]! 4702).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3108.bad beta1betaModes.m4702.bad row4702_addresses 200 87 = true := by decide +kernel

theorem row4702_window3 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3108).kinds (stencil GateBits.models[3]! 4702).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3108.bad beta1betaModes.m4702.bad row4702_addresses 287 70 = true := by decide +kernel

theorem row4702_window4 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩ (stencil GateBits.models[3]! 3108).kinds (stencil GateBits.models[3]! 4702).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m3108.bad beta1betaModes.m4702.bad row4702_addresses 357 39 = true := by decide +kernel

theorem row4702 : Transfer.Receipt (stencil GateBits.models[3]! 3108) (stencil GateBits.models[3]! 4702)
    beta1betaModes.m3108.bad beta1betaModes.m4702.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,3,2,6,5,4],[1,0,3,2,6,5,4]⟩,row4702_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join (Transfer.window_join (Transfer.window_join (Transfer.window_join row4702_window0 row4702_window1) row4702_window2) row4702_window3) row4702_window4)
  rw [row4702_length]
  exact h

theorem row4704 : Transfer.Receipt (stencil GateBits.models[3]! 3084) (stencil GateBits.models[3]! 4704)
    beta1betaModes.m3084.bad beta1betaModes.m4704.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,(wordBlock 7 60 0x9d3e84a8b1a3c893120c38109f3f74f1ebb72d5b3770c593368c172f58b54aa569d42648951a1457ef5db76ae59ad56c57a54ea51 ++
      wordBlock 7 36 0x306ce993470f1f405c7922854990225870d0a1838b18104091408180032e64d).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers158
