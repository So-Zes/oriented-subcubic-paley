module

public import Draft.Core.GateRowsData.Hubs422F
public import Draft.Core.GateRowsData.P2FW1
public import Draft.Core.GateRowsData.P2FW49
public import Draft.Core.GateRowsData.P4FW2401

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs422F

def projected : Projection := ⟨P4FW2401.weights,P2FW49.weights,P2FW1.weights⟩
theorem fits : projected.Matches ⟨4,2,2⟩ false :=
  ⟨P4FW2401.correct,P2FW49.correct,P2FW1.correct⟩

end Seven.GateStar.Hubs422F
