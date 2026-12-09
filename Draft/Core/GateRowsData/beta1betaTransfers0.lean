module

public import Draft.Core.GateRowsData.alpha1betaModesPart5
public import Draft.Core.GateRowsData.alpha1betaModesPart6
public import Draft.Core.GateRowsData.beta1betaModesPart3
public import Draft.Core.GateRowsData.beta1betaModesPart4
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers0

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row44 : Transfer.Receipt (stencil GateBits.models[1]! 157) (stencil GateBits.models[3]! 44)
    alpha1betaModes.m157.bad beta1betaModes.m44.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2],[1,4,5,2,3,0]⟩,(wordBlock 3 6 0x16ac).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row50 : Transfer.Receipt (stencil GateBits.models[1]! 131) (stencil GateBits.models[3]! 50)
    alpha1betaModes.m131.bad beta1betaModes.m50.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2],[1,4,5,2,3,0]⟩,(wordBlock 4 12 0x102534867ab9).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row52 : Transfer.Receipt (stencil GateBits.models[1]! 149) (stencil GateBits.models[3]! 52)
    alpha1betaModes.m149.bad beta1betaModes.m52.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2],[1,4,5,2,3,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row68 : Transfer.Receipt (stencil GateBits.models[1]! 133) (stencil GateBits.models[3]! 68)
    alpha1betaModes.m133.bad beta1betaModes.m68.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2],[1,4,5,2,3,0]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row70 : Transfer.Receipt (stencil GateBits.models[1]! 151) (stencil GateBits.models[3]! 70)
    alpha1betaModes.m151.bad beta1betaModes.m70.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2],[1,4,5,2,3,0]⟩,(wordBlock 3 6 0x13225).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row76 : Transfer.Receipt (stencil GateBits.models[1]! 125) (stencil GateBits.models[3]! 76)
    alpha1betaModes.m125.bad beta1betaModes.m76.bad :=
  ⟨.restore ⟨0,4,1,0⟩,⟨[1,0,2,3,0,4],[5,0,3,4,1,2],[1,4,5,2,3,0]⟩,(wordBlock 4 12 0xba9210543678).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row98 : Transfer.Receipt (stencil GateBits.models[10]! 871) (stencil GateBits.models[3]! 98)
    (alpha1betaModes.m871.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 871).kinds)) beta1betaModes.m98.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,3,1,5],[0,4,2,3,1,5]⟩,(wordBlock 2 3 0x6).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row104 : Transfer.Receipt (stencil GateBits.models[10]! 845) (stencil GateBits.models[3]! 104)
    (alpha1betaModes.m845.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 845).kinds)) beta1betaModes.m104.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,3,1,5],[0,4,2,3,1,5]⟩,(wordBlock 2 3 0x18).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem row106 : Transfer.Receipt (stencil GateBits.models[10]! 869) (stencil GateBits.models[3]! 106)
    (alpha1betaModes.m869.bad.map (Transfer.reversedWord (stencil GateBits.models[1]! 869).kinds)) beta1betaModes.m106.bad :=
  ⟨.restore ⟨2,5,3,1⟩,⟨[3,2,0,1,4,0],[0,4,2,3,1,5],[0,4,2,3,1,5]⟩,([]).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers0
