module

public import Draft.Core.GateRowsData.beta1betaModesPart1
public import Draft.Core.GateTransferReceipt

@[expose] public section

/-! # Rule maps and permuted exception indices on the printed elementary gate -/

namespace Seven.GateSheet.beta1betaTransfers134

open GateBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem row3732 : Transfer.Receipt (stencil GateBits.models[3]! 2760) (stencil GateBits.models[3]! 3732)
    beta1betaModes.m2760.bad beta1betaModes.m3732.bad :=
  ⟨.reverse,⟨[3,2,1,0,5,4],[1,0,2,5,4,3],[1,0,2,5,4,3]⟩,(wordBlock 6 54 0x5104524cd38f2cc2882461c00420c416ebecb6baa7a298e49667e086279d71b6995d8556d35cb3c31).toArray,
    by decide +kernel,by decide +kernel,by decide +kernel⟩

end Seven.GateSheet.beta1betaTransfers134
