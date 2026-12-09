module

public import Draft.Core.GateRowsData.Hubs440F
public import Draft.Core.GateRowsData.P0FW1
public import Draft.Core.GateRowsData.P4FW1
public import Draft.Core.GateRowsData.P4FW14

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs440F

def projected : Projection := ⟨P4FW14.weights,P4FW1.weights,P0FW1.weights⟩
theorem fits : projected.Matches ⟨4,4,0⟩ false :=
  ⟨P4FW14.correct,P4FW1.correct,P0FW1.correct⟩

end Seven.GateStar.Hubs440F
