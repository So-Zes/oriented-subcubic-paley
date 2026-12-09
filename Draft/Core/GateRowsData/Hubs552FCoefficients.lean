module

public import Draft.Core.GateRowsData.Hubs552F
public import Draft.Core.GateRowsData.P2FW1
public import Draft.Core.GateRowsData.P5FW2401
public import Draft.Core.GateRowsData.P5FW49

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs552F

def projected : Projection := ⟨P5FW2401.weights,P5FW49.weights,P2FW1.weights⟩
theorem fits : projected.Matches ⟨5,5,2⟩ false :=
  ⟨P5FW2401.correct,P5FW49.correct,P2FW1.correct⟩

end Seven.GateStar.Hubs552F
