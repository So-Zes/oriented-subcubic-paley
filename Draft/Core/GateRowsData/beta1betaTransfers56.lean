module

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

namespace Seven.GateSheet.beta1betaTransfers56

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row2212 : Transfer.Receipt (stencil GateBits.models[1]! 875) (stencil GateBits.models[3]! 2212)
    alpha1betaModes.m875.bad beta1betaModes.m2212.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 3 6 0x2162a).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2222 : Transfer.Receipt (stencil GateBits.models[1]! 885) (stencil GateBits.models[3]! 2222)
    alpha1betaModes.m885.bad beta1betaModes.m2222.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 4 12 0x879b6543a210).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2227 : Transfer.Receipt (stencil GateBits.models[1]! 850) (stencil GateBits.models[3]! 2227)
    alpha1betaModes.m850.bad beta1betaModes.m2227.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩,(wordBlock 4 12 0x836029a1b475).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2228 : Transfer.Receipt (stencil GateBits.models[1]! 859) (stencil GateBits.models[3]! 2228)
    alpha1betaModes.m859.bad beta1betaModes.m2228.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩,(wordBlock 6 48 0xb281c614b28921ca9d6e29d140f38d4d2be696091961759551a7deba90c28cc04402bb61).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2230 : Transfer.Receipt (stencil GateBits.models[1]! 877) (stencil GateBits.models[3]! 2230)
    alpha1betaModes.m877.bad beta1betaModes.m2230.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩,(wordBlock 7 60 0xa2c624faf6079c3668c982e76b53800aa8100ba4b966c982f8f2234574f9e3b5ab152b953a64b70ddb3546892a43c8501f509d329 ++
      wordBlock 7 30 0x704122038d182c53d9b521410d0c2b47f6691426488902c541d0).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2234 : Transfer.Receipt (stencil GateBits.models[1]! 833) (stencil GateBits.models[3]! 2234)
    alpha1betaModes.m833.bad beta1betaModes.m2234.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,(wordBlock 3 6 0x25611).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def row2236_addresses : Array Nat := (wordBlock 8 60 0x7c77023f5a3e7b0b497a796c6b605b78212a6d1e0857613d7e344d4a1c3a71384c4b2c16480f263c763651195020624f807f726e4e332d2f30322e31 ++
      wordBlock 8 60 0x25240a00150e5575702918747309070506680467535266434065630d584154640c1b5f01124737566a176f6935395e591a14131011225d5c1f1d237d ++
      wordBlock 8 9 0x3b46420345442b2827).toArray

theorem row2236_length : List.length alpha1betaModes.m851.bad = 129 := by decide +kernel

theorem row2236_window0 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 851).kinds (stencil GateBits.models[3]! 2236).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m851.bad beta1betaModes.m2236.bad row2236_addresses 0 100 = true := by decide +kernel

theorem row2236_window1 : Transfer.window (fun w => Transfer.Action.image ⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩ (stencil GateBits.models[1]! 851).kinds (stencil GateBits.models[3]! 2236).kinds w (.restore ⟨0,4,1,0⟩ : Transfer.Action))
    alpha1betaModes.m851.bad beta1betaModes.m2236.bad row2236_addresses 100 29 = true := by decide +kernel

theorem row2236 : Transfer.Receipt (stencil GateBits.models[1]! 851) (stencil GateBits.models[3]! 2236)
    alpha1betaModes.m851.bad beta1betaModes.m2236.bad := by
  refine ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2,6],[1,4,5,2,3,0,6]⟩,row2236_addresses,by decide +kernel,by decide +kernel,Transfer.checked_windows ?_⟩
  have h := (Transfer.window_join row2236_window0 row2236_window1)
  rw [row2236_length]
  exact h

theorem row2238 : Transfer.Receipt (stencil GateBits.models[1]! 869) (stencil GateBits.models[3]! 2238)
    alpha1betaModes.m869.bad beta1betaModes.m2238.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,3,1,2,5],[1,3,4,2,0,5]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row2246 : Transfer.Receipt (stencil GateBits.models[1]! 861) (stencil GateBits.models[3]! 2246)
    alpha1betaModes.m861.bad beta1betaModes.m2246.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[4,0,2,3,1,5],[1,4,2,3,0,5]⟩,(wordBlock 2 3 0x18).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers56
