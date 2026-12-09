module

public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers45

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row788 : Transfer.Receipt (stencil GateBits.models[1]! 375) (stencil GateBits.models[3]! 788)
    alpha1betaModes.m375.bad beta1betaModes.m788.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 4 12 0x54102b3a6987).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row790 : Transfer.Receipt (stencil GateBits.models[1]! 393) (stencil GateBits.models[3]! 790)
    alpha1betaModes.m393.bad beta1betaModes.m790.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 7 60 0x6704e386e3da0b04e98c34ed4c2676c01c24a911a21a7471526423a15ca5e4410b43467b1540758acb960a7c21e246d0093228a1a ++
      wordBlock 7 12 0x5ef80b6644464000fd539).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row794 : Transfer.Receipt (stencil GateBits.models[1]! 349) (stencil GateBits.models[3]! 794)
    alpha1betaModes.m349.bad beta1betaModes.m794.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 3 6 0x1ca81).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row796_addresses : Array Nat := (wordBlock 8 60 0xa8a6a4aaa2a19f9d236564626329461614131167007672755b174f4e7970430b0e0a087e5e54427d36777b7a78716f12747358575556317c5a5f6c8a ++
      wordBlock 8 60 0x1b2d359a6e850c5352948f9c994b9b96931d98978e8d8c09918382818018029590924a27252422897f86abad01a7a0a36b6168285150a59ea947ac2e ++
      wordBlock 8 60 0xb2b1b4b7b6bcb8baafaeb9b3bbb5b00d698b6087150607375d1f266d5c881e213020380f6a102f04451a2c4434490319482b33844d054c1c2a326659 ++
      wordBlock 8 9 0x413c3f403b3a393e3d).toArray

theorem row796_length : List.length alpha1betaModes.m367.bad = 189 := by decide +kernel

theorem row796_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 367).kinds (stencil GateBits.models[3]! 796).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m367.bad beta1betaModes.m796.bad row796_addresses 0 100 = true := by decide +kernel

theorem row796_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 367).kinds (stencil GateBits.models[3]! 796).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m367.bad beta1betaModes.m796.bad row796_addresses 100 89 = true := by decide +kernel

theorem row796 : Transfer.Receipt (stencil GateBits.models[1]! 367) (stencil GateBits.models[3]! 796)
    alpha1betaModes.m367.bad beta1betaModes.m796.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩,row796_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row796_window0 row796_window1)
  rw [row796_length]
  exact h

theorem row798 : Transfer.Receipt (stencil GateBits.models[1]! 385) (stencil GateBits.models[3]! 798)
    alpha1betaModes.m385.bad beta1betaModes.m798.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 3 6 0x2c4c8).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row802 : Transfer.Receipt (stencil GateBits.models[1]! 341) (stencil GateBits.models[3]! 802)
    alpha1betaModes.m341.bad beta1betaModes.m802.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 4 9 0x534617082).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row804 : Transfer.Receipt (stencil GateBits.models[1]! 359) (stencil GateBits.models[3]! 804)
    alpha1betaModes.m359.bad beta1betaModes.m804.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 5 21 0xf1062d040ca5966471e4c48d14).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row824_addresses : Array Nat := (wordBlock 8 60 0x2a2b2c2829333430312425320600070c0d010802090e0f0317221314230a040b10110512181b1c191d1f151620211e1a9192908f8e8d8a8b8c898887 ++
      wordBlock 8 60 0x6b74736d6e646263656661605f565758595d5c5a5b5e4b4a544e4f5552534746494851504c4d3b3c3a3943443d423e403f41363538374526272e2d2f ++
      wordBlock 8 27 0x7778797a7f8384807b7c858681827d7e7175767268676a696f706c).toArray

theorem row824_length : List.length beta1betaModes.m2496.bad = 147 := by decide +kernel

theorem row824_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 2496).kinds (stencil GateBits.models[3]! 824).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2496.bad beta1betaModes.m824.bad row824_addresses 0 100 = true := by decide +kernel

theorem row824_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 2496).kinds (stencil GateBits.models[3]! 824).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2496.bad beta1betaModes.m824.bad row824_addresses 100 47 = true := by decide +kernel

theorem row824 : Transfer.Receipt (stencil GateBits.models[3]! 2496) (stencil GateBits.models[3]! 824)
    beta1betaModes.m2496.bad beta1betaModes.m824.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩,row824_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row824_window0 row824_window1)
  rw [row824_length]
  exact h

def row842_addresses : Array Nat := (wordBlock 8 60 0x1a13160723030f082017102209180d0511141f0002120e191b1e1c0b0c04060a1d210115a7a6a5a4a3a2a09fa19c9d9e9a9b98999795969394919092 ++
      wordBlock 8 60 0x66626a6c5e554b5056584e4f524c4d575453514a595a3a3f37404149393d3e454247383b43443c484628242d292a322c2627332f36342b2e35253031 ++
      wordBlock 8 48 0x8a8081888c8283847f8d8e858687898f8b78737c776f7172707476797b7a756e7d7e6560686d5c5d5f6963646b5b6167).toArray

theorem row842_length : List.length beta1betaModes.m2488.bad = 168 := by decide +kernel

theorem row842_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 2488).kinds (stencil GateBits.models[3]! 842).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2488.bad beta1betaModes.m842.bad row842_addresses 0 100 = true := by decide +kernel

theorem row842_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩ (stencil GateBits.models[3]! 2488).kinds (stencil GateBits.models[3]! 842).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2488.bad beta1betaModes.m842.bad row842_addresses 100 68 = true := by decide +kernel

theorem row842 : Transfer.Receipt (stencil GateBits.models[3]! 2488) (stencil GateBits.models[3]! 842)
    beta1betaModes.m2488.bad beta1betaModes.m842.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,row842_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row842_window0 row842_window1)
  rw [row842_length]
  exact h

end Seven.GateSheet.beta1betaTransfers45
