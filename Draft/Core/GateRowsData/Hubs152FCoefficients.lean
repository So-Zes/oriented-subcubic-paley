import Draft.Core.GateRowsData.Hubs152F
import Draft.Core.GateRowsData.P1FW2401
import Draft.Core.GateRowsData.P2FW1
import Draft.Core.GateRowsData.P5FW49

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs152F

def projected : Projection := ⟨P1FW2401.weights,P5FW49.weights,P2FW1.weights⟩
theorem fits : projected.Matches ⟨1,5,2⟩ false :=
  ⟨P1FW2401.correct,P5FW49.correct,P2FW1.correct⟩

end Seven.GateStar.Hubs152F
