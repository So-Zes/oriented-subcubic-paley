module

public import Draft.Core.GateAlphaReversal
public import Draft.Core.GateRowsData.alpha1betaRevModes
public import Draft.Core.GateRowsData.alpha1betaTransportLevel1Read0

@[expose] public section

/-! # Applying the printed transformations to the elementary gate -/

namespace Seven.GateCore.CompactRows

open GateBits GateTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem cover10_44 : Covers (packedStencil 10 44).kinds (packedStencil 10 44).rules alpha1betaRevModes.m44.bad :=
  AlphaReversal.covers cover1_44

theorem cover10_50 : Covers (packedStencil 10 50).kinds (packedStencil 10 50).rules alpha1betaRevModes.m50.bad :=
  AlphaReversal.covers cover1_50

theorem cover10_52 : Covers (packedStencil 10 52).kinds (packedStencil 10 52).rules alpha1betaRevModes.m52.bad :=
  AlphaReversal.covers cover1_52

theorem cover10_125 : Covers (packedStencil 10 125).kinds (packedStencil 10 125).rules alpha1betaRevModes.m125.bad :=
  AlphaReversal.covers cover1_125

theorem cover10_131 : Covers (packedStencil 10 131).kinds (packedStencil 10 131).rules alpha1betaRevModes.m131.bad :=
  AlphaReversal.covers cover1_131

theorem cover10_133 : Covers (packedStencil 10 133).kinds (packedStencil 10 133).rules alpha1betaRevModes.m133.bad :=
  AlphaReversal.covers cover1_133

theorem cover10_149 : Covers (packedStencil 10 149).kinds (packedStencil 10 149).rules alpha1betaRevModes.m149.bad :=
  AlphaReversal.covers cover1_149

theorem cover10_151 : Covers (packedStencil 10 151).kinds (packedStencil 10 151).rules alpha1betaRevModes.m151.bad :=
  AlphaReversal.covers cover1_151

theorem cover10_176 : Covers (packedStencil 10 176).kinds (packedStencil 10 176).rules alpha1betaRevModes.m176.bad :=
  AlphaReversal.covers cover1_176

theorem cover10_178 : Covers (packedStencil 10 178).kinds (packedStencil 10 178).rules alpha1betaRevModes.m178.bad :=
  AlphaReversal.covers cover1_178

theorem cover10_184 : Covers (packedStencil 10 184).kinds (packedStencil 10 184).rules alpha1betaRevModes.m184.bad :=
  AlphaReversal.covers cover1_184

theorem cover10_194 : Covers (packedStencil 10 194).kinds (packedStencil 10 194).rules alpha1betaRevModes.m194.bad :=
  AlphaReversal.covers cover1_194

theorem cover10_196 : Covers (packedStencil 10 196).kinds (packedStencil 10 196).rules alpha1betaRevModes.m196.bad :=
  AlphaReversal.covers cover1_196

theorem cover10_200 : Covers (packedStencil 10 200).kinds (packedStencil 10 200).rules alpha1betaRevModes.m200.bad :=
  AlphaReversal.covers cover1_200

theorem cover10_202 : Covers (packedStencil 10 202).kinds (packedStencil 10 202).rules alpha1betaRevModes.m202.bad :=
  AlphaReversal.covers cover1_202

theorem cover10_204 : Covers (packedStencil 10 204).kinds (packedStencil 10 204).rules alpha1betaRevModes.m204.bad :=
  AlphaReversal.covers cover1_204

theorem cover10_208 : Covers (packedStencil 10 208).kinds (packedStencil 10 208).rules alpha1betaRevModes.m208.bad :=
  AlphaReversal.covers cover1_208

theorem cover10_210 : Covers (packedStencil 10 210).kinds (packedStencil 10 210).rules alpha1betaRevModes.m210.bad :=
  AlphaReversal.covers cover1_210

theorem cover10_220 : Covers (packedStencil 10 220).kinds (packedStencil 10 220).rules alpha1betaRevModes.m220.bad :=
  AlphaReversal.covers cover1_220

theorem cover10_226 : Covers (packedStencil 10 226).kinds (packedStencil 10 226).rules alpha1betaRevModes.m226.bad :=
  AlphaReversal.covers cover1_226

theorem cover10_228 : Covers (packedStencil 10 228).kinds (packedStencil 10 228).rules alpha1betaRevModes.m228.bad :=
  AlphaReversal.covers cover1_228

end Seven.GateCore.CompactRows
