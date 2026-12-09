module

public import Draft.Core.GateRowsData.Hubs521FCoefficients

@[expose] public section

/-! # Compare each stored hub entry with its three coefficient arrays -/

namespace Seven.GateStar.Hubs521F

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem span0 : chart.Span projected 0 49 :=
  HubTable.verified (lo := 0) (count := 49) (by decide +kernel)

end Seven.GateStar.Hubs521F
