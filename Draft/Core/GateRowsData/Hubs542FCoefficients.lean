module

public import Draft.Core.GateRowsData.Hubs542F
public import Draft.Core.GateRowsData.P2FW1
public import Draft.Core.GateRowsData.P4FW49
public import Draft.Core.GateRowsData.P5FW686

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs542F

def projected : Projection := ⟨P5FW686.weights,P4FW49.weights,P2FW1.weights⟩
theorem fits : projected.Matches ⟨5,4,2⟩ false :=
  ⟨P5FW686.correct,P4FW49.correct,P2FW1.correct⟩

end Seven.GateStar.Hubs542F
