module

public import Draft.Core.GateRowsData.Hubs455F
public import Draft.Core.GateRowsData.P4FW2401
public import Draft.Core.GateRowsData.P5FW1
public import Draft.Core.GateRowsData.P5FW49

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs455F

def projected : Projection := ⟨P4FW2401.weights,P5FW49.weights,P5FW1.weights⟩
theorem fits : projected.Matches ⟨4,5,5⟩ false :=
  ⟨P4FW2401.correct,P5FW49.correct,P5FW1.correct⟩

end Seven.GateStar.Hubs455F
