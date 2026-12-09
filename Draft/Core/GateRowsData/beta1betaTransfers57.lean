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

namespace Seven.GateSheet.beta1betaTransfers57

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2248 : Transfer.Receipt (stencil GateBits.models[1]! 879) (stencil GateBits.models[3]! 2248)
    alpha1betaModes.m879.bad beta1betaModes.m2248.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 7 60 0x3af52a446a13870d01fbe83141b31298c01423d8af2044b15284d62b0a1182d8e3150d24e9cb86ef0d9a142cf9e10c8b8e7671743 ++
      wordBlock 7 12 0x44823006b094826cd0cc4).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2252 : Transfer.Receipt (stencil GateBits.models[1]! 835) (stencil GateBits.models[3]! 2252)
    alpha1betaModes.m835.bad beta1betaModes.m2252.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row2254_addresses : Array Nat := (wordBlock 7 60 0xab5299a413e6e88cfcc5fe35cfcc58ef2f06e7552e712326196f5d391b72edbb52a48968cd8b2c78854287020a1489d2a6448d4a8 ++
      wordBlock 7 60 0x11989d90cd860b041e71688c019756f889002573ed8fb35ead3bf719bdc82c5087169bb03c700e6f3cf8efdbaf4f448f52a342b60 ++
      wordBlock 7 3 0xd4a2f).toArray

theorem row2254_length : List.length alpha1betaModes.m853.bad = 123 := by decide +kernel

theorem row2254_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 853).kinds (stencil GateBits.models[3]! 2254).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m853.bad beta1betaModes.m2254.bad row2254_addresses 0 100 = true := by decide +kernel

theorem row2254_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 853).kinds (stencil GateBits.models[3]! 2254).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m853.bad beta1betaModes.m2254.bad row2254_addresses 100 23 = true := by decide +kernel

theorem row2254 : Transfer.Receipt (stencil GateBits.models[1]! 853) (stencil GateBits.models[3]! 2254)
    alpha1betaModes.m853.bad beta1betaModes.m2254.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩,row2254_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row2254_window0 row2254_window1)
  rw [row2254_length]
  exact h

theorem row2256 : Transfer.Receipt (stencil GateBits.models[1]! 871) (stencil GateBits.models[3]! 2256)
    alpha1betaModes.m871.bad beta1betaModes.m2256.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 2 3 0x6).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2260 : Transfer.Receipt (stencil GateBits.models[1]! 827) (stencil GateBits.models[3]! 2260)
    alpha1betaModes.m827.bad beta1betaModes.m2260.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2262 : Transfer.Receipt (stencil GateBits.models[1]! 845) (stencil GateBits.models[3]! 2262)
    alpha1betaModes.m845.bad beta1betaModes.m2262.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 2 3 0x18).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row2282_addresses : Array Nat := (wordBlock 8 60 0x52494a48454b4c464347443a3d3b3e42413f40393c3638379196949798999592938b8f8e888c898d908a8785868183827c7d7f7e84807b797a787677 ++
      wordBlock 8 60 0x130e11140c0f0d10040705080a0b090306000201727473756a6b6d6c71706f6e696661626465636760685d5e5f59565a575c5b58505554534e4f514d ++
      wordBlock 8 34 0x2e2f3130343532332b26272a29282c2d25241d201e21231f22171c1b1a1516191812).toArray

theorem row2282_length : List.length beta1betaModes.m2334.bad = 154 := by decide +kernel

theorem row2282_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 2334).kinds (stencil GateBits.models[3]! 2282).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2334.bad beta1betaModes.m2282.bad row2282_addresses 0 100 = true := by decide +kernel

theorem row2282_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩ (stencil GateBits.models[3]! 2334).kinds (stencil GateBits.models[3]! 2282).kinds w (.reverse : Transfer.Action))
    beta1betaModes.m2334.bad beta1betaModes.m2282.bad row2282_addresses 100 54 = true := by decide +kernel

theorem row2282 : Transfer.Receipt (stencil GateBits.models[3]! 2334) (stencil GateBits.models[3]! 2282)
    beta1betaModes.m2334.bad beta1betaModes.m2282.bad := by
  refine ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,2,3,6,5],[1,0,3,4,2,6,5]⟩,row2282_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row2282_window0 row2282_window1)
  rw [row2282_length]
  exact h

theorem row2300 : Transfer.Receipt (stencil GateBits.models[3]! 2326) (stencil GateBits.models[3]! 2300)
    beta1betaModes.m2326.bad beta1betaModes.m2300.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,(wordBlock 5 21 0x4288600d2708c9ec6b92b51907).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2306 : Transfer.Receipt (stencil GateBits.models[3]! 2332) (stencil GateBits.models[3]! 2306)
    beta1betaModes.m2332.bad beta1betaModes.m2306.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,4,3,2,6,5],[1,0,4,3,2,6,5]⟩,(wordBlock 6 42 0x810259a7a688218e489b75a71f7965585d94914133d428e2cd24c1461c80c4).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers57
