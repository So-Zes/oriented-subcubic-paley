module

public import Draft.Core.GateAlphaReversal
public import Draft.Core.GateRowsData.alpha1betaRevModes
public import Draft.Core.GateRowsData.alpha1betaTransportLevel2Read0

@[expose] public section

/-! # Applying the printed transformations to the elementary gate -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover10_68 : Covers (packedStencil 10 68).kinds (packedStencil 10 68).rules alpha1betaRevModes.m68.bad :=
  AlphaReversal.covers cover1_68

theorem cover10_70 : Covers (packedStencil 10 70).kinds (packedStencil 10 70).rules alpha1betaRevModes.m70.bad :=
  AlphaReversal.covers cover1_70

theorem cover10_76 : Covers (packedStencil 10 76).kinds (packedStencil 10 76).rules alpha1betaRevModes.m76.bad :=
  AlphaReversal.covers cover1_76

theorem cover10_157 : Covers (packedStencil 10 157).kinds (packedStencil 10 157).rules alpha1betaRevModes.m157.bad :=
  AlphaReversal.covers cover1_157

end Seven.GateCore.CompactRows
