module

public import Draft.Core.GateOrbitSupply
public import Draft.Core.GateRowsData.TetraPrefixLists

@[expose] public section

/-! # Completeness of each of the five scalar prefix lists -/

namespace Seven.GateBits.TetraPrefixes

open GateTable

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem p0_complete : prefixRepresentatives []=p0.toList := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem p11_complete : prefixRepresentatives [.mark,.mark]=p11.toList := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem p12_complete : prefixRepresentatives [.mark,.run]=p12.toList := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem p21_complete : prefixRepresentatives [.run,.mark]=p21.toList := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem p22_complete : prefixRepresentatives [.run,.run]=p22.toList := by decide +kernel


end Seven.GateBits.TetraPrefixes
