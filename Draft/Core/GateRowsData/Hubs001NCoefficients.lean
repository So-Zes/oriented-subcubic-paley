module

public import Draft.Core.GateRowsData.Hubs001N
public import Draft.Core.GateRowsData.P0NW2
public import Draft.Core.GateRowsData.P1NW1

@[expose] public section

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs001N

def projected : Projection := ⟨P0NW2.weights,P0NW2.weights,P1NW1.weights⟩
theorem fits : projected.Matches ⟨0,0,1⟩ true :=
  ⟨P0NW2.correct,P0NW2.correct,P1NW1.correct⟩

end Seven.GateStar.Hubs001N
