module

public import Draft.Core.GateScale
public import Draft.Core.GateRowsData.GammaIrreducible6Expanded
public import Draft.Core.GateRowsData.GammaIrreducible6Modes

@[expose] public section

/-! # The explicitly printed exceptional words under the two palette multipliers -/

namespace Seven.GateBits.GammaIrreducible6Expansion

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand630 : GateTable.signedOrbit [.tip,.mark,.run,.mark,.run] GammaIrreducible6Modes.m630.bad=GammaIrreducible6Expanded.m630.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand652 : GateTable.signedOrbit [.tip,.mark,.mark,.run,.run] GammaIrreducible6Modes.m652.bad=GammaIrreducible6Expanded.m652.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand658 : GateTable.signedOrbit [.tip,.mark,.mark,.run,.run] GammaIrreducible6Modes.m658.bad=GammaIrreducible6Expanded.m658.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand660 : GateTable.signedOrbit [.tip,.mark,.mark,.run,.run] GammaIrreducible6Modes.m660.bad=GammaIrreducible6Expanded.m660.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand676 : GateTable.signedOrbit [.tip,.mark,.mark,.run,.run] GammaIrreducible6Modes.m676.bad=GammaIrreducible6Expanded.m676.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand678 : GateTable.signedOrbit [.tip,.mark,.mark,.run,.run] GammaIrreducible6Modes.m678.bad=GammaIrreducible6Expanded.m678.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand684 : GateTable.signedOrbit [.tip,.mark,.mark,.run,.run] GammaIrreducible6Modes.m684.bad=GammaIrreducible6Expanded.m684.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand1058 : GateTable.signedOrbit [.tip,.run,.mark,.mark,.mark,.mark] GammaIrreducible6Modes.m1058.bad=GammaIrreducible6Expanded.m1058.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand1060 : GateTable.signedOrbit [.tip,.mark,.run,.mark,.mark,.mark] GammaIrreducible6Modes.m1060.bad=GammaIrreducible6Expanded.m1060.bad := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem expand1066 : GateTable.signedOrbit [.tip,.mark,.mark,.mark,.mark,.mark,.mark] GammaIrreducible6Modes.m1066.bad=GammaIrreducible6Expanded.m1066.bad := by decide +kernel


end Seven.GateBits.GammaIrreducible6Expansion
