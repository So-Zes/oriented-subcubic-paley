module

public import Draft.Core.GateRowsData.BetaPrefixLists
public import Draft.Core.GateScalarReceipt

@[expose] public section

/-! # The least numbered prefixes of the elementary beta rows -/

namespace Seven.GateSheet.BetaScalarPrefixes

open GateBits Scalars

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem p33 : representatives [.tip,.tip] = BetaPrefixes.p33.toList := by
  decide +kernel

theorem p331 : representatives [.tip,.tip,.mark] = BetaPrefixes.p331.toList := by
  decide +kernel

theorem p332 : representatives [.tip,.tip,.run] = BetaPrefixes.p332.toList := by
  decide +kernel

end Seven.GateSheet.BetaScalarPrefixes
