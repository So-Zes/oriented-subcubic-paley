module

public import Draft.Core.GateScale
public import Draft.Core.GateRowsData.TetraIrreducible3Expanded
public import Draft.Core.GateRowsData.TetraIrreducible3Modes

@[expose] public section

/-! # The explicitly printed exceptional words under the two palette multipliers -/

namespace Seven.GateBits.TetraIrreducible3Expansion

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand610 : GateTable.signedOrbit [.mark,.run,.mark,.mark,.mark,.run] TetraIrreducible3Modes.m610.bad=TetraIrreducible3Expanded.m610.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand615 : GateTable.signedOrbit [.mark,.run,.mark,.mark,.run] TetraIrreducible3Modes.m615.bad=TetraIrreducible3Expanded.m615.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand616 : GateTable.signedOrbit [.mark,.mark,.run,.mark,.mark,.run] TetraIrreducible3Modes.m616.bad=TetraIrreducible3Expanded.m616.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand625 : GateTable.signedOrbit [.mark,.mark,.run,.mark,.run] TetraIrreducible3Modes.m625.bad=TetraIrreducible3Expanded.m625.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand631 : GateTable.signedOrbit [.mark,.mark,.run,.mark,.run] TetraIrreducible3Modes.m631.bad=TetraIrreducible3Expanded.m631.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand661 : GateTable.signedOrbit [.mark,.mark,.mark,.run,.run] TetraIrreducible3Modes.m661.bad=TetraIrreducible3Expanded.m661.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand687 : GateTable.signedOrbit [.mark,.mark,.mark,.run,.run] TetraIrreducible3Modes.m687.bad=TetraIrreducible3Expanded.m687.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand688 : GateTable.signedOrbit [.mark,.mark,.mark,.mark,.run,.run] TetraIrreducible3Modes.m688.bad=TetraIrreducible3Expanded.m688.bad := by decide +kernel


end Seven.GateBits.TetraIrreducible3Expansion
