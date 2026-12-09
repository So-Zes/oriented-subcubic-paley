module

public import Draft.Core.GateRowsData.K4Modes
public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.alpha1betaTransfers1

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row149 : Transfer.Receipt (stencil GateBits.models[0]! 400) (stencil GateBits.models[1]! 149)
    K4Modes.m400.bad alpha1betaModes.m149.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[5,2,1,4,3,0],[5,2,1,4,3,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row151 : Transfer.Receipt (stencil GateBits.models[0]! 394) (stencil GateBits.models[1]! 151)
    K4Modes.m394.bad alpha1betaModes.m151.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[5,2,1,4,3,0],[5,2,1,4,3,0]⟩,(wordBlock 3 6 0x2505a).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row157 : Transfer.Receipt (stencil GateBits.models[0]! 472) (stencil GateBits.models[1]! 157)
    K4Modes.m472.bad alpha1betaModes.m157.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[5,2,1,4,3,0],[5,2,1,4,3,0]⟩,(wordBlock 3 6 0x86a5).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row176 : Transfer.Receipt (stencil GateBits.models[0]! 347) (stencil GateBits.models[1]! 176)
    K4Modes.m347.bad alpha1betaModes.m176.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,2,1,3,0],[4,2,1,3,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row178 : Transfer.Receipt (stencil GateBits.models[0]! 341) (stencil GateBits.models[1]! 178)
    K4Modes.m341.bad alpha1betaModes.m178.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,2,1,3,0],[4,2,1,3,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row184 : Transfer.Receipt (stencil GateBits.models[0]! 419) (stencil GateBits.models[1]! 184)
    K4Modes.m419.bad alpha1betaModes.m184.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,2,1,3,0],[4,2,1,3,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row194 : Transfer.Receipt (stencil GateBits.models[0]! 293) (stencil GateBits.models[1]! 194)
    K4Modes.m293.bad alpha1betaModes.m194.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,2,1,3,0],[4,2,1,3,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row196 : Transfer.Receipt (stencil GateBits.models[0]! 287) (stencil GateBits.models[1]! 196)
    K4Modes.m287.bad alpha1betaModes.m196.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,2,1,3,0],[4,2,1,3,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row200 : Transfer.Receipt (stencil GateBits.models[0]! 371) (stencil GateBits.models[1]! 200)
    K4Modes.m371.bad alpha1betaModes.m200.bad :=
  ⟨.restore ⟨2,4,3,0⟩,⟨[0,1,3,2,0],[4,1,3,2,0],[4,1,3,2,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.alpha1betaTransfers1
