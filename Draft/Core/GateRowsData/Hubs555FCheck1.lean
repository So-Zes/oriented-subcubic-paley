module

public import Draft.Core.GateRowsData.Hubs555FCoefficients

@[expose] public section

/-! # Compare each stored hub entry with its three coefficient arrays -/

namespace Seven.GateStar.Hubs555F

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem span1 : chart.Span projected 49 98 :=
  HubTable.verified (lo := 49) (count := 49) (by decide +kernel)

end Seven.GateStar.Hubs555F
