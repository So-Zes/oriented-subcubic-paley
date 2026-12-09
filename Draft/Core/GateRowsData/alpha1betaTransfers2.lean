module

public import Draft.Core.GateRowsData.K4Modes
public import Draft.Core.GateRowsData.alpha1betaModesPart0
public import Draft.Core.GateRowsData.alpha1betaModesPart1
public import Draft.Core.GateRowsData.alpha1betaModesPart3
public import Draft.Core.GateRowsData.alpha1betaModesPart4
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.alpha1betaTransfers2

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row202 : Transfer.Receipt (stencil GateBits.models[0]! 365) (stencil GateBits.models[1]! 202)
    K4Modes.m365.bad alpha1betaModes.m202.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[5,2,1,4,3,0],[5,2,1,4,3,0]⟩,(wordBlock 3 6 0x1a868).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row204 : Transfer.Receipt (stencil GateBits.models[0]! 359) (stencil GateBits.models[1]! 204)
    K4Modes.m359.bad alpha1betaModes.m204.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,1,3,2,0],[4,1,3,2,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row208 : Transfer.Receipt (stencil GateBits.models[0]! 443) (stencil GateBits.models[1]! 208)
    K4Modes.m443.bad alpha1betaModes.m208.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,1,3,2,0],[4,1,3,2,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row210 : Transfer.Receipt (stencil GateBits.models[0]! 437) (stencil GateBits.models[1]! 210)
    K4Modes.m437.bad alpha1betaModes.m210.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,1,3,2,0],[4,1,3,2,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row220 : Transfer.Receipt (stencil GateBits.models[0]! 311) (stencil GateBits.models[1]! 220)
    K4Modes.m311.bad alpha1betaModes.m220.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,2,1,3,0],[4,2,1,3,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row226 : Transfer.Receipt (stencil GateBits.models[0]! 389) (stencil GateBits.models[1]! 226)
    K4Modes.m389.bad alpha1betaModes.m226.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,1,3,2,0],[4,1,3,2,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row228 : Transfer.Receipt (stencil GateBits.models[0]! 383) (stencil GateBits.models[1]! 228)
    K4Modes.m383.bad alpha1betaModes.m228.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,1,3,2,0],[4,1,3,2,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.alpha1betaTransfers2
