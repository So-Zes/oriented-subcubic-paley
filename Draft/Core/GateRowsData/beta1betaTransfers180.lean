module

public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers180

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row5190 : Transfer.Receipt (stencil GateBits.models[3]! 2598) (stencil GateBits.models[3]! 5190)
    beta1betaModes.m2598.bad beta1betaModes.m5190.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,(wordBlock 6 54 0x38f41128b30d2481c61440c2040aeca6aa279669238a14d281f55475c61769959b7b5d33b6ebf0c72).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers180
