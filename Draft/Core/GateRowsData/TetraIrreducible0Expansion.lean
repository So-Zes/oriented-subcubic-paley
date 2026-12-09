module

public import Draft.Core.GateScale
public import Draft.Core.GateRowsData.TetraIrreducible0Expanded
public import Draft.Core.GateRowsData.TetraIrreducible0Modes

@[expose] public section

/-! # The explicitly printed exceptional words under the two palette multipliers -/

namespace Seven.GateBits.TetraIrreducible0Expansion

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand125 : GateTable.signedOrbit [.run,.run,.mark,.mark,.mark] TetraIrreducible0Modes.m125.bad=TetraIrreducible0Expanded.m125.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand131 : GateTable.signedOrbit [.run,.mark,.run,.mark,.mark] TetraIrreducible0Modes.m131.bad=TetraIrreducible0Expanded.m131.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand150 : GateTable.signedOrbit [.run,.mark,.run,.mark] TetraIrreducible0Modes.m150.bad=TetraIrreducible0Expanded.m150.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand151 : GateTable.signedOrbit [.mark,.run,.mark,.run,.mark] TetraIrreducible0Modes.m151.bad=TetraIrreducible0Expanded.m151.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand156 : GateTable.signedOrbit [.mark,.run,.run,.mark] TetraIrreducible0Modes.m156.bad=TetraIrreducible0Expanded.m156.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand157 : GateTable.signedOrbit [.mark,.mark,.run,.run,.mark] TetraIrreducible0Modes.m157.bad=TetraIrreducible0Expanded.m157.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand203 : GateTable.signedOrbit [.run,.mark,.mark,.mark,.run] TetraIrreducible0Modes.m203.bad=TetraIrreducible0Expanded.m203.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand228 : GateTable.signedOrbit [.mark,.mark,.run,.run] TetraIrreducible0Modes.m228.bad=TetraIrreducible0Expanded.m228.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand229 : GateTable.signedOrbit [.mark,.mark,.mark,.run,.run] TetraIrreducible0Modes.m229.bad=TetraIrreducible0Expanded.m229.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand311 : GateTable.signedOrbit [.run,.mark,.mark,.run,.mark] TetraIrreducible0Modes.m311.bad=TetraIrreducible0Expanded.m311.bad := by decide +kernel


end Seven.GateBits.TetraIrreducible0Expansion
