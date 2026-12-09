module

public import Draft.Core.GateOrbitSupply
public import Draft.Core.GateRowsData.GammaPrefixLists

@[expose] public section

/-! # Completeness of each of the five scalar prefix lists -/

namespace Seven.GateBits.GammaPrefixes

open GateTable

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem p0_complete : prefixRepresentatives []=p0.toList := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem p3_complete : prefixRepresentatives [.tip]=p3.toList := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem p31_complete : prefixRepresentatives [.tip,.mark]=p31.toList := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem p32_complete : prefixRepresentatives [.tip,.run]=p32.toList := by decide +kernel


end Seven.GateBits.GammaPrefixes
