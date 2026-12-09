module

public import Draft.Core.GateRowsData.K4Modes
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.alpha1betaTransfers0

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row44 : Transfer.Receipt (stencil GateBits.models[0]! 375) (stencil GateBits.models[1]! 44)
    K4Modes.m375.bad alpha1betaModes.m44.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,1,0,3,2],[2,1,4,3,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row50 : Transfer.Receipt (stencil GateBits.models[0]! 453) (stencil GateBits.models[1]! 50)
    K4Modes.m453.bad alpha1betaModes.m50.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,1,0,3,2],[2,1,4,3,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row52 : Transfer.Receipt (stencil GateBits.models[0]! 447) (stencil GateBits.models[1]! 52)
    K4Modes.m447.bad alpha1betaModes.m52.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,1,0,3,2],[2,1,4,3,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row68 : Transfer.Receipt (stencil GateBits.models[0]! 399) (stencil GateBits.models[1]! 68)
    K4Modes.m399.bad alpha1betaModes.m68.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,1,0,3,2],[2,1,4,3,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row70 : Transfer.Receipt (stencil GateBits.models[0]! 393) (stencil GateBits.models[1]! 70)
    K4Modes.m393.bad alpha1betaModes.m70.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,1,0,3,2],[2,1,4,3,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row76 : Transfer.Receipt (stencil GateBits.models[0]! 471) (stencil GateBits.models[1]! 76)
    K4Modes.m471.bad alpha1betaModes.m76.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,1,0,3,2],[2,1,4,3,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row125 : Transfer.Receipt (stencil GateBits.models[0]! 376) (stencil GateBits.models[1]! 125)
    K4Modes.m376.bad alpha1betaModes.m125.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[5,2,1,4,3,0],[5,2,1,4,3,0]⟩,(wordBlock 4 12 0x63b2a9054817).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row131 : Transfer.Receipt (stencil GateBits.models[0]! 454) (stencil GateBits.models[1]! 131)
    K4Modes.m454.bad alpha1betaModes.m131.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[5,2,1,4,3,0],[5,2,1,4,3,0]⟩,(wordBlock 4 12 0x258103467ab9).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row133 : Transfer.Receipt (stencil GateBits.models[0]! 448) (stencil GateBits.models[1]! 133)
    K4Modes.m448.bad alpha1betaModes.m133.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[5,2,1,4,3,0],[5,2,1,4,3,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.alpha1betaTransfers0
