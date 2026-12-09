module

public import Draft.Core.GateRowsData.Hubs525F
public import Draft.Core.GateRowsData.P2FW49
public import Draft.Core.GateRowsData.P5FW1
public import Draft.Core.GateRowsData.P5FW2401

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs525F

def projected : Projection := ⟨P5FW2401.weights,P2FW49.weights,P5FW1.weights⟩
theorem fits : projected.Matches ⟨5,2,5⟩ false :=
  ⟨P5FW2401.correct,P2FW49.correct,P5FW1.correct⟩

end Seven.GateStar.Hubs525F
