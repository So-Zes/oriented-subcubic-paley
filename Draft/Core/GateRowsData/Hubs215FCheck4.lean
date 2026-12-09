module

public import Draft.Core.GateRowsData.Hubs215FCoefficients

@[expose] public section

/-! # Compare each stored hub entry with its three coefficient arrays -/

namespace Seven.GateStar.Hubs215F

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem span4 : chart.Span projected 196 245 :=
  HubTable.verified (lo := 196) (count := 49) (by decide +kernel)

end Seven.GateStar.Hubs215F
