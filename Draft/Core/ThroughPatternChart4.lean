module

public import Draft.Core.ThroughNumericCharts
public import Draft.Core.ThroughPatternCover

@[expose] public section

/-! # Port orders realising each of the thirty possible contacts -/

namespace Seven.Through.Frame.Pattern


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem chart4_agrees : chart4.Agrees (portCodes 4) := by decide +kernel

end Seven.Through.Frame.Pattern
