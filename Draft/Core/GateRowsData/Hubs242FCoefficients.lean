module

public import Draft.Core.GateRowsData.Hubs242F
public import Draft.Core.GateRowsData.P2FW1
public import Draft.Core.GateRowsData.P2FW686
public import Draft.Core.GateRowsData.P4FW49

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs242F

def projected : Projection := ⟨P2FW686.weights,P4FW49.weights,P2FW1.weights⟩
theorem fits : projected.Matches ⟨2,4,2⟩ false :=
  ⟨P2FW686.correct,P4FW49.correct,P2FW1.correct⟩

end Seven.GateStar.Hubs242F
