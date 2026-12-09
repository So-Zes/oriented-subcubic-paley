module

public import Draft.Core.GateRowsData.Hubs142F
public import Draft.Core.GateRowsData.P1FW686
public import Draft.Core.GateRowsData.P2FW1
public import Draft.Core.GateRowsData.P4FW49

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs142F

def projected : Projection := ⟨P1FW686.weights,P4FW49.weights,P2FW1.weights⟩
theorem fits : projected.Matches ⟨1,4,2⟩ false :=
  ⟨P1FW686.correct,P4FW49.correct,P2FW1.correct⟩

end Seven.GateStar.Hubs142F
