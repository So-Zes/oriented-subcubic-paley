module

public import Draft.Core.GateRowsData.Hubs252FCoefficients

@[expose] public section

/-! # Compare each stored hub entry with its three coefficient arrays -/

namespace Seven.GateStar.Hubs252F

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem span6 : chart.Span projected 294 343 :=
  HubTable.verified (lo := 294) (count := 49) (by decide +kernel)

end Seven.GateStar.Hubs252F
