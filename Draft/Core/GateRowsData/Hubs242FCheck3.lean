module

public import Draft.Core.GateRowsData.Hubs242FCoefficients

@[expose] public section

/-! # Compare each stored hub entry with its three coefficient arrays -/

namespace Seven.GateStar.Hubs242F

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem span3 : chart.Span projected 147 196 :=
  HubTable.verified (lo := 147) (count := 49) (by decide +kernel)

end Seven.GateStar.Hubs242F
