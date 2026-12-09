module

public import Draft.Core.GateRowsData.WideTransfer3x770Join
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart2
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers44

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row752 : Transfer.Receipt (stencil GateBits.models[1]! 371) (stencil GateBits.models[3]! 752)
    alpha1betaModes.m371.bad beta1betaModes.m752.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 7 60 0xac172d308964d18d483110f242f8a5cb152839d0480c9fc607099c1251c3cb54d24891aa251c3668c8676287a3730db203e78e8b ++
      wordBlock 7 21 0x4ea13c0294e093257ae12137d11b9142ae601).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row754 : Transfer.Receipt (stencil GateBits.models[1]! 389) (stencil GateBits.models[3]! 754)
    alpha1betaModes.m389.bad beta1betaModes.m754.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 3 6 0x1d501).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row764 : Transfer.Receipt (stencil GateBits.models[1]! 399) (stencil GateBits.models[3]! 764)
    alpha1betaModes.m399.bad beta1betaModes.m764.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 6 36 0x79f8608e22db4500161c169738511431534f2892060c27527194d8).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row769 : Transfer.Receipt (stencil GateBits.models[1]! 364) (stencil GateBits.models[3]! 769)
    alpha1betaModes.m364.bad beta1betaModes.m769.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩,(wordBlock 5 18 0xe640061709644960d6454f).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row770 : Transfer.Receipt (stencil GateBits.models[1]! 373) (stencil GateBits.models[3]! 770)
    alpha1betaModes.m373.bad beta1betaModes.m770.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩,(wordBlock 7 60 0x46a0d32309d3062ae9a9f3878e8d2cd972a7ee512d1c1420270d04880601099206d9b062dc60b0e056291ef21c082ad7c623123a0 ++
      wordBlock 7 18 0x2449952e64d284c9454aee13e7a28ba4).toArray,
    by decide +kernel,by decide +kernel,WideTransfer3x770.checked⟩

def row772_addresses : Array Nat := (wordBlock 8 60 0x2c236f8a504f4e4d225221908f8e8d8c8b47302089888786460f92322b4a59444342412a39295b605f5e5d5c3b281e5758555680276e631f3c933149 ++
      wordBlock 8 60 0x812d7065256c3f7e6d090c100e0d140704055a85740a0b08121311191a16627306362467796a69683d35346b7d7c7b7a848366332f777876757f5402 ++
      wordBlock 8 39 0x1c1b1d9799989a9d9e969b9c615364263e95384c3a4017822e715191487294374b151803000145).toArray

theorem row772_length : List.length alpha1betaModes.m391.bad = 159 := by decide +kernel

theorem row772_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 391).kinds (stencil GateBits.models[3]! 772).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m391.bad beta1betaModes.m772.bad row772_addresses 0 100 = true := by decide +kernel

theorem row772_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 391).kinds (stencil GateBits.models[3]! 772).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m391.bad beta1betaModes.m772.bad row772_addresses 100 59 = true := by decide +kernel

theorem row772 : Transfer.Receipt (stencil GateBits.models[1]! 391) (stencil GateBits.models[3]! 772)
    alpha1betaModes.m391.bad beta1betaModes.m772.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩,row772_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row772_window0 row772_window1)
  rw [row772_length]
  exact h

theorem row776 : Transfer.Receipt (stencil GateBits.models[1]! 347) (stencil GateBits.models[3]! 776)
    alpha1betaModes.m347.bad beta1betaModes.m776.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 3 6 0x14ec).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row778_addresses : Array Nat := (wordBlock 8 60 0x552322201e545219513f58391576114a47440602266c6b1d1c6a1b18685756753210600d490a5a0182252421811f1a8584591474486f2b097a790300 ++
      wordBlock 8 60 0xb08807f275b78333631866167377c6e3d5c073c737b7e7d17160f4f5328704529722c2a6d77832d2f41042e5e636665876435710e34434b4e4d894c ++
      wordBlock 8 30 0x8a8d8e908c8b92959493918f4213120562695f30403a3e388846503b5d0c).toArray

theorem row778_length : List.length alpha1betaModes.m365.bad = 150 := by decide +kernel

theorem row778_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 365).kinds (stencil GateBits.models[3]! 778).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m365.bad beta1betaModes.m778.bad row778_addresses 0 100 = true := by decide +kernel

theorem row778_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 365).kinds (stencil GateBits.models[3]! 778).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m365.bad beta1betaModes.m778.bad row778_addresses 100 50 = true := by decide +kernel

theorem row778 : Transfer.Receipt (stencil GateBits.models[1]! 365) (stencil GateBits.models[3]! 778)
    alpha1betaModes.m365.bad beta1betaModes.m778.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩,row778_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row778_window0 row778_window1)
  rw [row778_length]
  exact h

theorem row780 : Transfer.Receipt (stencil GateBits.models[1]! 383) (stencil GateBits.models[3]! 780)
    alpha1betaModes.m383.bad beta1betaModes.m780.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 2 3 0x21).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers44
