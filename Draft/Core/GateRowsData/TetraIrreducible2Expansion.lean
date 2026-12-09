module

public import Draft.Core.GateScale
public import Draft.Core.GateRowsData.TetraIrreducible2Expanded
public import Draft.Core.GateRowsData.TetraIrreducible2Modes

@[expose] public section

/-! # The explicitly printed exceptional words under the two palette multipliers -/

namespace Seven.GateBits.TetraIrreducible2Expansion

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand500 : GateTable.signedOrbit [.run,.mark,.mark,.run] TetraIrreducible2Modes.m500.bad=TetraIrreducible2Expanded.m500.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand527 : GateTable.signedOrbit [.run,.mark,.mark,.mark,.run] TetraIrreducible2Modes.m527.bad=TetraIrreducible2Expanded.m527.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand553 : GateTable.signedOrbit [.mark,.mark,.mark,.run,.run] TetraIrreducible2Modes.m553.bad=TetraIrreducible2Expanded.m553.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand572 : GateTable.signedOrbit [.run,.mark,.mark,.run] TetraIrreducible2Modes.m572.bad=TetraIrreducible2Expanded.m572.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand578 : GateTable.signedOrbit [.run,.mark,.mark,.run] TetraIrreducible2Modes.m578.bad=TetraIrreducible2Expanded.m578.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand583 : GateTable.signedOrbit [.mark,.run,.mark,.mark,.run] TetraIrreducible2Modes.m583.bad=TetraIrreducible2Expanded.m583.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand589 : GateTable.signedOrbit [.mark,.mark,.run,.mark,.run] TetraIrreducible2Modes.m589.bad=TetraIrreducible2Expanded.m589.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand599 : GateTable.signedOrbit [.run,.mark,.mark,.mark,.run] TetraIrreducible2Modes.m599.bad=TetraIrreducible2Expanded.m599.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand605 : GateTable.signedOrbit [.run,.mark,.mark,.mark,.run] TetraIrreducible2Modes.m605.bad=TetraIrreducible2Expanded.m605.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand609 : GateTable.signedOrbit [.run,.mark,.mark,.mark,.run] TetraIrreducible2Modes.m609.bad=TetraIrreducible2Expanded.m609.bad := by decide +kernel


end Seven.GateBits.TetraIrreducible2Expansion
