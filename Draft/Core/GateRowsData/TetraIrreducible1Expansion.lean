module

public import Draft.Core.GateScale
public import Draft.Core.GateRowsData.TetraIrreducible1Expanded
public import Draft.Core.GateRowsData.TetraIrreducible1Modes

@[expose] public section

/-! # The explicitly printed exceptional words under the two palette multipliers -/

namespace Seven.GateBits.TetraIrreducible1Expansion

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand341 : GateTable.signedOrbit [.run,.run,.mark,.mark,.mark] TetraIrreducible1Modes.m341.bad=TetraIrreducible1Expanded.m341.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand347 : GateTable.signedOrbit [.run,.mark,.run,.mark,.mark] TetraIrreducible1Modes.m347.bad=TetraIrreducible1Expanded.m347.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand368 : GateTable.signedOrbit [.run,.run,.mark,.mark,.mark,.mark] TetraIrreducible1Modes.m368.bad=TetraIrreducible1Expanded.m368.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand374 : GateTable.signedOrbit [.run,.mark,.run,.mark,.mark,.mark] TetraIrreducible1Modes.m374.bad=TetraIrreducible1Expanded.m374.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand383 : GateTable.signedOrbit [.run,.mark,.run,.mark,.mark] TetraIrreducible1Modes.m383.bad=TetraIrreducible1Expanded.m383.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand389 : GateTable.signedOrbit [.run,.mark,.run,.mark,.mark] TetraIrreducible1Modes.m389.bad=TetraIrreducible1Expanded.m389.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand394 : GateTable.signedOrbit [.mark,.run,.mark,.run,.mark,.mark] TetraIrreducible1Modes.m394.bad=TetraIrreducible1Expanded.m394.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand400 : GateTable.signedOrbit [.mark,.mark,.run,.run,.mark,.mark] TetraIrreducible1Modes.m400.bad=TetraIrreducible1Expanded.m400.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand419 : GateTable.signedOrbit [.run,.mark,.mark,.run,.mark] TetraIrreducible1Modes.m419.bad=TetraIrreducible1Expanded.m419.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand446 : GateTable.signedOrbit [.run,.mark,.mark,.mark,.run,.mark] TetraIrreducible1Modes.m446.bad=TetraIrreducible1Expanded.m446.bad := by decide +kernel


end Seven.GateBits.TetraIrreducible1Expansion
