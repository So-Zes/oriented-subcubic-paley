module

public import Draft.Core.GateRowsData.Hubs224F
public import Draft.Core.GateRowsData.P2FW14
public import Draft.Core.GateRowsData.P2FW686
public import Draft.Core.GateRowsData.P4FW1

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs224F

def projected : Projection := ⟨P2FW686.weights,P2FW14.weights,P4FW1.weights⟩
theorem fits : projected.Matches ⟨2,2,4⟩ false :=
  ⟨P2FW686.correct,P2FW14.correct,P4FW1.correct⟩

end Seven.GateStar.Hubs224F
