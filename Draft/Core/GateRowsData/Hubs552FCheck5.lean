module

public import Draft.Core.GateRowsData.Hubs552FCoefficients

@[expose] public section

/-! # Compare each stored hub entry with its three coefficient arrays -/

namespace Seven.GateStar.Hubs552F

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem span5 : chart.Span projected 245 294 :=
  HubTable.verified (lo := 245) (count := 49) (by decide +kernel)

end Seven.GateStar.Hubs552F
