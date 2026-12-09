module

public import Draft.Core.GateRowsData.AlphaPrefixLists
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # The least numbered prefixes of the elementary alpha rows -/

namespace Seven.GateSheet.AlphaScalarPrefixes

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem p0 : representatives [] = AlphaPrefixes.p0.toList := by
  decide +kernel

theorem p31 : representatives [.tip,.mark] = AlphaPrefixes.p31.toList := by
  decide +kernel

theorem p311 : representatives [.tip,.mark,.mark] = AlphaPrefixes.p311.toList := by
  decide +kernel

theorem p312 : representatives [.tip,.mark,.run] = AlphaPrefixes.p312.toList := by
  decide +kernel

theorem p32 : representatives [.tip,.run] = AlphaPrefixes.p32.toList := by
  decide +kernel

end Seven.GateSheet.AlphaScalarPrefixes
