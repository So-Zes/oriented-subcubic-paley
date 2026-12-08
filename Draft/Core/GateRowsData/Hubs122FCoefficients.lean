import Draft.Core.GateRowsData.Hubs122F
import Draft.Core.GateRowsData.P1FW2401
import Draft.Core.GateRowsData.P2FW1
import Draft.Core.GateRowsData.P2FW49

/-! # The three coefficient arrays of a signed star -/

namespace Seven.GateStar.Hubs122F

def projected : Projection := ⟨P1FW2401.weights,P2FW49.weights,P2FW1.weights⟩
theorem fits : projected.Matches ⟨1,2,2⟩ false :=
  ⟨P1FW2401.correct,P2FW49.correct,P2FW1.correct⟩

end Seven.GateStar.Hubs122F
